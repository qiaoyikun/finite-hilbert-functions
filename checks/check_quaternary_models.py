"""Verify the two integral tables and determinantal data of each pencil label.

Run with python3 -B checks/check_quaternary_models.py. This file exercises
the executable and gives independent finite tests, separate from Lean proofs.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations
from check_tangent import echelon, orbit_dimension
from check_tables import unpack, query
from check_quaternary_samples import BASE, edges, rank, lower

PAIRS = list(combinations_with_replacement(range(4), 2))

def minors(rows, k):
    entries = dict(zip(PAIRS, zip(*rows)))
    result = []
    for i in combinations(range(4), k):
        for j in combinations(range(4), k):
            poly = [0]*(k+1)
            for p in permutations(j):
                sign = (-1)**sum(a > b for a, b in combinations(p, 2))
                acc = [sign]
                for u, v in zip(i,p):
                    a, b = entries[min(u, v), max(u, v)]
                    acc = [x*a+y*b for x, y in zip(acc+[0],[0]+acc)]
                poly = [x+y for x, y in zip(poly,acc)]
            if any(poly):
                result.append(poly)
    return result

def ranks(rows):
    return tuple(len(echelon(dict(enumerate(v)) for v in minors(rows, k))) for k in (4, 3, 2))


FIXED_RANKS = ([(1, 4, 3)]*3 + [(1, 3, 3), (1, 4, 3)] + [(1, 3, 3)]*3
               + [(1, 2, 3), (1, 2, 2)]*2 + [(0, 3, 3), (0, 1, 3)]
               + [(0, 1, 3), (0, 1, 2)]*2 + [(0, 0, 3)] + [(0, 0, 1)]*2)


def check_model(report, x):
    assert report["label"] == x
    rows = report["matrices"]
    assert len(rows) == 2 and all(len(row) == 10 for row in rows)
    assert all(type(c) is int for row in rows for c in row)
    assert len(echelon(dict(enumerate(row)) for row in rows)) == 2
    if x in BASE:
        assert ranks(rows) == FIXED_RANKS[BASE.index(x)]
    else:
        assert ranks(rows) == (1, 4, 3)
        if x == "G(infinity)":
            i, j, d = 0, 1, 1
        else:
            t = Q(x[2:-1])
            i, j, d = t.numerator if t else 1, t.numerator, t.denominator
        assert minors(rows, 4) == [[i*d**3, 4*j*d**3, 0, 4*d**4, 0]]
    p = rank(x)
    assert report["presentation"] == p and report["targets"] == edges(x)
    assert report["below"] == [y for y in BASE if y in lower(x)]
    for side, q in [("output", 2), ("relation", 8)]:
        h = (1, 4, q)
        tab = report[side+"Table"]
        assert tab["label"] == x
        basis, mul = unpack(h, tab)
        assert all(j < 4 and k >= 4 for _, j, k, _ in tab["entries"])
        if side == "output":
            assert rows == [[mul[w].get(k, 0) for w in PAIRS] for k in (4, 5)]
        else:
            # The weighted rows must span the kernel. Its codimension
            # and the two independent rows are checked separately.
            for row in rows:
                for k in range(4, 12):
                    assert not sum(c*(1+(i != j))*mul[i, j].get(k, 0)
                                   for c, (i, j) in zip(row, PAIRS))
        assert orbit_dimension(h, x, lambda *_: (basis, mul)) == p
        deriv = 4*len(basis) - p
        assert report[side] == {"law": len(basis)**2-deriv, "derivations": deriv}


def main():
    values = sorted({Q(n, d) for n in range(-7, 8) for d in range(1, 6)}
                    | {Q(-26, 64), Q(-28, 64), Q(10**44+1, 10**25-1)})
    names = BASE + ("G(infinity)",) + tuple(f"G({v})" for v in values)
    bad = ["G(-27/64)", "G(-54/128)", "G(2/0)", "G(0.1)", "G()", "R12", "E8", "D0",
           "R-1", "", [], True, 2, ["D", "G(1)"]]
    data = query("--quaternary-model-jsonl", list(names)+bad+[["G(2/4)"]])
    models = {}
    for label in names:
        row = next(data)
        check_model(row, label)
        models[label] = row
    for _ in bad:
        assert "error" in next(data)
    assert next(data) == models["G(1/2)"]
    for key in ("outputTable", "relationTable"):
        assert len({str(row[key]["entries"]) for row in models.values()}) == len(names)
    print(f"Checked {len(names)} pencils, {2*len(names)} integral tables and "
          f"{len(bad)} rejections. Polar relations, minor ranks, Hilbert functions, "
          "associativity and derivations agree.")


if __name__ == "__main__":
    main()
