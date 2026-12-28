"""Cross-check arbitrary rational pairs against exact minors and known orbits.

No floating-point arithmetic or external Python packages are required.
The finite tests here complement the unrestricted Lean theorems.
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from random import Random

from check_quaternary_models import PAIRS, check_model, minors, ranks
from check_quaternary_samples import BASE, edges, lower, rank
from check_tables import query, unpack
from check_tangent import echelon, orbit_dimension


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def random_invertible(n, rng):
    while True:
        M = [[Q(rng.randint(-4, 4), rng.choice((1, 1, 2, 3))) for _ in range(n)]
             for _ in range(n)]
        if len(echelon(dict(enumerate(row)) for row in M)) == n:
            return M


def transform(rows, rng):
    g = random_invertible(4, rng)
    h = random_invertible(2, rng)
    result = []
    for row in rows:
        d = dict(zip(PAIRS, row))
        def form(i, j):
            return sum(g[i][u]*g[j][v]*d[min(u, v), max(u, v)]
                       for u, v in product(range(4), repeat=2))
        result.append([form(i, j) for i, j in PAIRS])
    return [[dot(r, col) for col in zip(*result)] for r in h]


def det(rows):
    p = minors(rows, 4)
    return p[0] if p else [0]*5


def simple_name(rows):
    a, b, c, d, e = [Q(v, mult) for v, mult in zip(det(rows), (1, 4, 6, 4, 1))]
    i = a*e - 4*b*d + 3*c*c
    j = a*c*e + 2*b*c*d - c**3 - a*d*d - b*b*e
    if i**3 == 27*j**2:
        return None
    return "G(infinity)" if not j else f"G({-i**3/(64*j**2)})"


def quad_rank(poly):
    a, b, c = poly
    return 2 if b*b != 4*a*c else int(any(poly))


def hessian_rank(poly):
    a, b, c, d = poly
    # Compute f_xx f_yy - f_xy^2 directly.
    return quad_rank((12*a*c-4*b*b, 36*a*d-4*b*c, 12*b*d-4*c*c))


def verify_input(rows, r, label):
    assert r["kind"] == "quaternary-pencil"
    assert r["outputRank"] == len(echelon(dict(enumerate(v)) for v in rows))
    assert [Q(a)*k for a, k in zip(r["determinant"], (1, 4, 6, 4, 1))] == det(rows)
    _, r3, r2 = ranks(rows)
    assert (r["width3"], r["width2"]) == (r3, r2)
    assert r["quadraticRank"] == (quad_rank(minors(rows, 2)[-1]) if r2 == 1 else None)
    assert r["hessianRank"] == (hessian_rank(minors(rows, 3)[-1]) if r3 == 1 else None)
    assert r["label"] == label, (r["label"], label, rows)
    if label is None:
        assert r["outputRank"] < 2 and "outputTable" not in r and "canonical" not in r
        return
    assert r["outputRank"] == 2
    D = lcm(*(Q(x).denominator for row in rows for x in row))
    assert D == r["denominator"]
    integral = [[int(D*c) for c in row] for row in rows]
    for field, q in (("outputTable", 2), ("relationTable", 8)):
        h = (1, 4, q)
        assert r[field]["label"] == label
        basis, mul = unpack(h, r[field])
        assert all(j < 4 and k >= 4 for _, j, k, _ in r[field]["entries"])
        assert orbit_dimension(h, label, lambda *_: (basis, mul)) == rank(label)
        if q == 2:
            assert [[mul[p].get(k, 0) for p in PAIRS] for k in (4, 5)] == integral
        else:
            for row in integral:
                for k in range(4, 12):
                    assert sum(c*(1+(i != j))*mul[i, j].get(k, 0)
                               for c, (i, j) in zip(row, PAIRS)) == 0


def encode(rows, flat=False):
    x, y = [[str(k) for k in r] for r in rows]
    return x+y if flat else [x, y]


def expected(a, b):
    return dict(source=a, target=b, isomorphic=a == b,
                strict=b in lower(a), cover=b in edges(a),
                reverseStrict=a in lower(b), reverseCover=a in edges(b))


def main():
    rng = Random(20261223)
    names = BASE + ("G(infinity)", "G(0)", "G(-1)", "G(1/2)", "G(-13/32)",
                    "G(-7/16)", "G(123456789/1000000000)")
    models = dict(zip(names, query("--quaternary-model-jsonl", names)))
    changed, cases = {}, []
    for name in names:
        rows = models[name]["matrices"]
        changed[name] = encode(transform(rows, rng))
        cases.extend((name, v) for v in (rows, rows[::-1], transform(rows, rng),
                                         transform(rows, rng), transform(rows, rng)))
    for _ in range(18):
        rows = [[Q(rng.randint(-6, 6), rng.randint(1, 6)) for _ in PAIRS] for _ in range(2)]
        if (label := simple_name(rows)) is not None:
            cases.append((label, rows))
    zero = [0]*10
    cases.append((None, [zero, zero]))
    for label in ("R0", "D", "E4", "E7", "G(infinity)"):
        x = models[label]["matrices"][0]
        cases.extend([(None, [x, zero]), (None, [zero, x]), (None, [x, [Q(-3*i, 5) for i in x]])])
    bad = [[], [1]*19, [1]*21, ["1/0"]+[0]*19, ["-"]+[0]*19, [0.0]*20,
           [True]*20, [[1]*9, [2]*11], [[1]*11, [2]*9], "D", None]
    queries = [encode(rows, i % 2) for i, (_, rows) in enumerate(cases)]
    first = models["R0"]["matrices"]
    data = query("--quaternary-pencil-jsonl", queries+bad+[first])
    success = 0
    for label, rows in cases:
        result = next(data)
        verify_input(rows, result, label)
        if label is not None:
            success += 1
            if label not in models:
                models[label] = result["canonical"]
                check_model(models[label], label)
            assert result["canonical"] == models[label]
    for _ in bad:
        assert "error" in next(data)
    assert next(data)["canonical"] == models["R0"]
    print(f"Verified {success} independent and {len(cases)-success} dependent pairs, "
          f"{2*success} input tables, {len(models)} canonical labels and {len(bad)} bad requests.",
          flush=True)

    comparisons = [(x, y, expected(x, y)) for x, y in product(names, repeat=2)]
    for i, x in enumerate(names):
        y = names[(i+1) % len(names)]
        comparisons.extend([(changed[x], changed[y], expected(x, y)),
                            (x, changed[x], expected(x, x)),
                            (changed[y], x, expected(y, x))])
    errors = [[], ["R12", "D"], ["E0", "G(-27/64)"], [zero+zero, "D"], [1, None], 1]
    ans = query("--quaternary-compare-jsonl",
                [[x, y] for x, y, _ in comparisons]+errors+[["R1", "R4"]])
    for x, y, e in comparisons:
        actual = next(ans)
        assert actual == e, (x, y, actual, e)
    for _ in errors:
        assert "error" in next(ans)
    assert next(ans) == expected("R1", "R4")
    print(f"Verified {len(comparisons)} comparisons in both directions, "
          f"{len(errors)} rejections and recovery after bad lines.")


if __name__ == "__main__":
    main()
