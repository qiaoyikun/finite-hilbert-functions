"""Exact tests on small F7, F9 (positive tail) and F10 diagrams.

Run python3 -B checks/check_tangent.py.  We check representatives and a
dimension drop of one on each sampled arrow. Only strict decrease is
necessary in general. This test does not establish orbit inclusion.
Only the maximal ideal is stored. Basis vectors 1,...,e denote x,...,x^e.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product

from hasse import diagram


def chain(e, extra):
    """Commutative table with a pure x chain and 'extra' further vectors."""
    basis = range(1, e + extra + 1)
    mul = {(i, j): {} for i in basis for j in basis}

    def put(i, j, terms):
        mul[i, j] = mul[j, i] = {k: int(v) for k, v in terms.items() if v}

    for i in range(1, e + 1):
        for j in range(1, e - i + 1):
            put(i, j, {i + j: 1})
    return basis, mul, put


def f7(e, label):
    basis, mul, put = chain(e, 4)
    y, xy, yy, r = range(e + 1, e + 5)
    letter, sub = label
    a, b, c = dict(O=(1, 0, 1), C=(0, 0, 1), R=(0, 1, 0), D=(1, 0, 0))[letter]
    d = sub in "*'"
    v = label in ("O+", "C+", "Dv")
    w = label in ("R+", "Dw", "D*")
    put(1, y, {xy: 1})
    put(y, y, {yy: 1})
    for i, j in [(2, y), (1, xy)]:
        put(i, j, {r: a})
    for i, j in [(1, yy), (xy, y)]:
        put(i, j, {r: b, e-1: a*d, e: v})
    put(y, yy, {r: c, e-1: b*d, e: w})
    put(y, r, {e: d})
    put(2, yy, {e: a*d})
    put(xy, xy, {e: a*d})
    put(xy, yy, {e: b*d})
    put(yy, yy, {e: c*d})
    return basis, mul


def f9(e, label):
    basis, mul, put = chain(e, 3)
    y, z, w = range(e + 1, e + 4)
    letter, sub = label
    if letter in "DS":
        # p = Y. At e = 3 the double-root test is d^2 + 4 b^3 = 0.
        b, d = (0, 1) if letter == "S" else ((-1, 2) if e == 3 else (1, 0))
        put(y, w, {e: 1})
        put(1, y, {w: b})
        put(y, y, {w: d, e-1: b})
        put(z, z, {e: int(sub)})
    else:
        # Nonzero off-diagonal entries are scaled to 1.
        put(1, y, {w: letter == "C"})
        put(1, z, {w: letter == "A"})
        put(y, y, {w: letter in "AB", e: label in ("R2", "R1", "Cg", "Ca")})
        put(y, z, {w: letter == "R", e: label in ("A1", "B1", "Ct")})
        put(z, z, {e: sub in "2gh"})
    return basis, mul


def f10(e, label):
    layer, digits = label.split(":")
    p, z = int(layer), 2*e + 1
    basis, mul, put = chain(e, e + 1)
    if p == 2:
        # Extra vectors e+i are y^i in the split case.
        for i in range(1, e + 1):
            for j in range(1, e-i+1):
                put(e+i, e+j, {e+i+j: 1})
        put(z, z, {e: digits[0] == "2", 2*e: digits[1] == "2"})
        put(e+1, z, {e: digits[0] == "1"})
        put(1, z, {2*e: digits[1] == "1"})
    else:
        # Now e+i denotes x^(i-1)y.
        for i in range(1, e + 1):
            for j in range(1, e-i+1):
                put(i, e+j, {e+i+j: 1})
                if i+j+p-2 <= e and (p < e or digits.endswith("+")):
                    put(e+i, e+j, {i+j+p-2: 1})
        tag = digits[:2]
        put(e+1, z, {e: tag in ("21", "11"), 2*e: tag == "10"})
        put(z, z, {e: tag == "22", 2*e: tag in ("21", "20")})
    return basis, mul


def echelon(rows):
    """Return an exact basis of the row span over Q."""
    pivots = {}
    for terms in rows:
        row = {k: v for k, v in terms.items() if v}
        while row:
            i = min(row)
            factor = row[i]
            if i not in pivots:
                pivots[i] = {k: Fraction(v, factor) for k, v in row.items()}
                break
            for k, v in pivots[i].items():
                row[k] = row.get(k, 0) - factor*v
                if not row[k]:
                    del row[k]
    return list(pivots.values())


def leibniz(basis, mul):
    """D(ij) - D(i)j - iD(j) = 0 in coordinates D(source, target)."""
    for i, j in combinations_with_replacement(basis, 2):
        rows = {out: defaultdict(int) for out in basis}
        for k, c in mul[i, j].items():
            for out in basis:
                rows[out][k, out] += c
        for left, right in ((i, j), (j, i)):
            for k in basis:
                for out, c in mul[k, right].items():
                    rows[out][left, k] -= c
        yield from rows.values()


def orbit_dimension(h, label, model):
    basis, mul = model(len(h)-1, label)

    def times(v, i):
        ans = defaultdict(int)
        for j, c in v.items():
            for k, a in mul[j, i].items():
                ans[k] += a*c
        return {k: a for k, a in ans.items() if a}

    for i, j, k in product(basis, repeat=3):
        assert times(mul[i, j], k) == times(mul[j, k], i), (h, label, i, j, k)
    power = [{i: 1} for i in basis]
    for expected in h[1:]:
        nxt = echelon(times(v, i) for v in power for i in basis)
        assert len(power)-len(nxt) == expected, (h, label, expected)
        power = nxt
    assert not power, (h, label)
    # Generating tuples form an open set in m^n, with fibres Aut(A)
    # over the ideal orbit. In characteristic zero dim Aut(A) = dim Der(A).
    # Derivations preserve m and extend uniquely from m by D(1) = 0.
    deriv = len(basis)**2 - len(echelon(leibniz(basis, mul)))
    n = h[1] if len(h) > 1 else 0
    return n*len(basis) - deriv


def check(h, model):
    row, edges = diagram(h)
    dims = {v: orbit_dimension(h, v, model) for v in edges}
    assert dims
    for u, targets in edges.items():
        for v in targets:
            assert dims[u] - dims[v] == 1, (h, u, v, dims[u], dims[v])
    print(f"{row} e={len(h)-1}: {len(edges)} tables, {sum(map(len, edges.values()))}"
          f" arrows, orbit dimensions {min(dims.values())}..{max(dims.values())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for e in (5, 7, 8):
        check((1, 2, 3, 2) + (1,)*(e-3), f7)
    for e in (3, 4, 5, 7):
        check((1, 3, 2) + (1,)*(e-2), f9)
    for e in (3, 4, 6, 7):
        check((1, 3) + (2,)*(e-1), f10)
