"""Check the plane cubic calculator by differentiation in a monomial basis."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod
from random import Random

from check_tables import query, unpack
from check_tangent import orbit_dimension


MON = list(combinations_with_replacement(range(3), 3))
GRID = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0),
        (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1), (1, 1, 1)]
NODE = Q(-27, 4)
SINGULAR = {
    "P": ([0,0,0,0,0,0,0,0,0,1], 2, ["D"], []),
    "D": ([0,0,1,0,0,0,0,0,0,0], 4, ["L"], ["P"]),
    "L": ([0,0,1,0,0,0,0,0,0,1], 5, ["F", "G"], ["D"]),
    "F": ([0,0,0,0,1,0,0,0,0,0], 6, ["S"], ["L"]),
    "G": ([0,0,1,0,0,0,0,0,1,0], 6, ["S", "C"], ["L"]),
    "S": ([0,0,0,0,1,0,0,0,0,1], 7, ["N"], ["F", "G"]),
    "C": ([0,0,1,0,0,0,1,0,0,0], 7, "all regular", ["G"]),
    "N": ([0,0,1,0,0,0,1,0,NODE,NODE], 8, [], ["C", "S"]),
}


def evaluate(c, p):
    return sum(a*p[i]*p[j]*p[k] for a, (i,j,k) in zip(c, MON))


def det(x, y, z):
    return sum(x[i]*(y[i-2]*z[i-1]-y[i-1]*z[i-2]) for i in range(3))


def convert(c, rows, factor=1):
    out = [Q(0)]*10
    for s, (i, j, k) in zip(c, MON):
        if not s:
            continue
        for u, v, w in product(range(3), repeat=3):
            r = MON.index(tuple(sorted((u, v, w))))
            out[r] += factor*s*rows[i][u]*rows[j][v]*rows[k][w]
    return out


def derivative(c, i, j):
    out = [Q(0)]*10
    for s, abc in zip(c, MON):
        if i in abc:
            letters = list(abc)
            letters.remove(i)
            letters.append(j)
            out[MON.index(tuple(sorted(letters)))] += abc.count(i)*s
    return out


def affine_rank(c):
    basis = {}
    for i, j in product(range(3), repeat=2):
        r = derivative(c, i, j)
        # Use last pivots on ordinary coefficient vectors. Euler's identity
        # puts the original form in the span of these nine vectors.
        for q in reversed(range(10)):
            if r[q]:
                if q not in basis:
                    basis[q] = [x/r[q] for x in r]
                    break
                r = [x-r[q]*y for x, y in zip(r, basis[q])]
    return len(basis)


def hessian(c):
    # Coefficient vectors of the six second-order partial derivatives.
    m = [[[Q(0)]*3 for _ in range(3)] for _ in range(3)]
    for s, abc in zip(c, MON):
        for i, j in product(range(3), repeat=2):
            letters = list(abc)
            if i not in letters:
                continue
            a = letters.count(i)
            letters.remove(i)
            if j not in letters:
                continue
            a *= letters.count(j)
            letters.remove(j)
            m[i][j][letters[0]] += a*s
    out = [Q(0)]*10
    for u, v, w in product(range(3), repeat=3):
        r = MON.index(tuple(sorted((u, v, w))))
        out[r] += det(*[[m[i][j][k] for j in range(3)]
                        for i, k in enumerate((u,v,w))])/24
    return out


def signature(c, i, j):
    h = hessian(c)
    for t in (1, 2, 3):
        h1 = hessian([x+t*y for x, y in zip(c, h)])
        assert h1 == [y-t*i*x+t*t*(i*y-3*j*x)+t**3*(i*i*x/3+j*y)
                      for x, y in zip(c, h)]


def smooth_model(t):
    a, b = (1, 0) if t is None else (t, t or 1)
    return [0,0,1,0,0,0,1,0,a,b], 8, [], ["C"]


def smooth_name(t):
    if t == NODE:
        return "N"
    return "W(infinity)" if t is None else f"W({t})"


def classify(r, i, j):
    if i == j == 0:
        return {3:"P", 5:"D", 6:"L", 7:"G", 8:"C"}[r]
    t = i**3/j**2 if j else None
    if r == 9:
        return smooth_name(t)
    assert t == NODE
    return {7:"F", 8:"S"}[r]


def data():
    rng = Random(46013)
    def rand(n=4):
        return Q(rng.randint(-n, n), rng.randint(1, n))
    def matrix():
        while True:
            rows = [[rand(3) for _ in range(3)] for _ in range(3)]
            if det(*rows):
                return rows
    yield [Q(0)]*10, None, None
    forms = {k: v[0] for k,v in SINGULAR.items()}
    for t in [None, 0, 1, -1, Q(-27, 5), Q(8, 9), Q(10**36+3, 10**24+7)]:
        forms[smooth_name(t)] = smooth_model(t)[0]
    for label, coefficients in forms.items():
        c = list(map(Q, coefficients))
        a, b = c[8:10] if label == "N" or label.startswith("W") else (
            (Q(-1, 48), Q(-1, 864)) if label in {"S", "F"} else (Q(0), Q(0)))
        yield c, label, (a,b)
        for _ in range(14):
            M, s = matrix(), rand() or Q(1)
            d = s * det(*M)
            yield convert(c, M, s), label, (a*d**4, b*d**6)
    # The nodal trinomial is far from the short Weierstrass presentation.
    yield list(map(Q, [0,0,0,0,1,0,1,0,0,1])), "N", None
    for sign in [-1, 1]:
        for i in range(10):
            for j in range(i,10):
                c = [Q(0)]*10
                c[i] += 1
                c[j] += sign
                yield c, None, None
    for _ in range(96):
        yield [rand(6) for _ in range(10)], None, None


def verify_tables(c, report):
    squares = list(combinations_with_replacement(range(3), 2))
    D = prod(x.denominator for x in c)
    d = [int(D*x) for x in c]
    p = next(i for i in range(10) if d[i])
    assert D == report["denominatorProduct"] and p == report["pivot"]
    coeffs = [6 if len(set(t)) == 1 else 2 if len(set(t)) == 2 else 1 for t in MON]
    slots = {k: i+9 for i, k in enumerate(j for j in range(10) if j != p)}
    for q, field in [(9, "relationTable"), (1, "outputTable")]:
        h = (1,3,6,q)
        T = report[field]
        assert T["label"] == report["label"]
        basis, mul = unpack(h, T)
        for i,j in combinations_with_replacement(basis, 2):
            expected = {}
            if j < 3:
                expected = {3+squares.index((i,j)): 1}
            elif i < 3 and j < 9:
                k = MON.index(tuple(sorted((i,) + squares[j-3])))
                if q == 1:
                    if d[k]:
                        expected = {9: d[k]*coeffs[k]}
                elif k == p:
                    expected = {slot: -d[t] for t,slot in slots.items() if d[t]}
                else:
                    expected = {slots[k]: d[p]}
            assert mul[i,j] == expected, (h,i,j,mul[i,j],expected)
        assert orbit_dimension(h, report["label"], lambda *_: (basis,mul)) == report["presentation"]


def verify(c, expected, pair, out):
    if not any(c):
        assert out == {"kind":"zero"}
        return None
    assert out["kind"] == "plane-cubic"
    i, j = map(Q, [out["i"], out["j"]])
    signature(c, i, j)
    if pair is not None:
        assert pair == (i, j), (pair, i, j)
    r = affine_rank(c)
    assert r == out["affineRank"]
    label = classify(r, i, j)
    assert label == out["label"] and expected in (None,label), (c,expected,label,out)
    x = next(x for x in GRID if evaluate(c, x))
    assert tuple(map(Q, out["sample"])) == x and Q(out["value"]) == evaluate(c,x)
    model, p, src, tgt = SINGULAR.get(label, smooth_model(i**3/j**2 if j else None))
    assert list(map(Q, out["model"])) == model
    assert out["smooth"] == (label not in SINGULAR)
    assert (out["targets"], out["sources"]) == (tgt,src)
    assert out["incoming"] == (len(src) if src != "all regular" else "continuum")
    assert out["outgoing"] == len(tgt)
    assert p == out["presentation"] == r-1
    assert out["relation"] == {"law":270+p, "derivations":54-p}
    assert out["output"] == {"law":70+p, "derivations":30-p}
    verify_tables(c, out)
    return label


def main():
    rows = list(data())
    bad = [[], [0]*9, [0]*11, ["3/0"]+[0]*9, ["abc"]*10, [True]*10, [None]*10, {}]
    args = [[str(x) if x.denominator != 1 else x.numerator for x in c] for c, _, _ in rows]
    answers = query("--plane-cubic-jsonl", args+bad)
    labels = set()
    for c, expected, pair in rows:
        labels.add(verify(c, expected, pair, next(answers)))
    for _ in bad:
        assert "error" in next(answers)
    labels.remove(None)
    assert SINGULAR.keys() <= labels
    print(f"Passed {len(rows)} cubic forms, {len(labels)} classes, all eight singular "
          f"types, {2*sum(any(c) for c,_,_ in rows)} integral tables and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    main()
