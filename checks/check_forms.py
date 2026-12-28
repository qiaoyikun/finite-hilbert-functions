"""Test coefficient-only binary queries against exact marked point calculations.

Use Gaussian rationals, including conjugate factors and points at infinity.
Compare cross ratios directly. Rebuild signature rows by multiplying the
marked linear factors, independently of the Lean power-sum implementation.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb

from check_binary import partitions, entries, vertex
from check_binary_tables import normalize
from check_tables import query


@dataclass(frozen=True)
class G:
    x: Q
    y: Q = Q(0)

    def __add__(self, b):
        return G(self.x+b.x, self.y+b.y)

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return G(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x)

    def __truediv__(self, b):
        z = self * G(b.x, -b.y)
        n = b.x*b.x + b.y*b.y
        return G(Q(z.x, n), Q(z.y, n))

    def __pow__(self, n):
        if n < 0:
            return (one/self)**(-n)
        return one if n == 0 else self * self**(n-1)


zero, one, I = G(0), G(1), G(0, 1)


def factors(pairs):
    a = [one]
    for u, v in pairs:
        a = [u*x+v*y for x, y in zip(a+[zero], [zero]+a)]
    return a


def point(x):
    return (zero, one) if x is None else (one, x)


def form(us):
    c = factors(map(point, us))
    assert all(not z.y for z in c)
    return [Q(z.x, comb(len(us), j)) for j, z in enumerate(c)]


def move(u):
    # A projectivity interchanging 1 and infinity, followed by a scaling.
    x, y = point(u)
    return None if x == y else (G(2)*y+x)/(y-x)


def det(x, y):
    a, b = point(x)
    c, d = point(y)
    return a*d-b*c


def chart(u, a, b, c):
    def f(x):
        if x == b:
            return None
        return (det(x, a)*det(c, b))/(det(x, b)*det(c, a))
    return Counter(map(f, u))


def equivalent(u, v):
    p, q = Counter(u), Counter(v)
    if sorted(p.values()) != sorted(q.values()):
        return False
    if len(p) <= 3:
        return True
    a = tuple(p)[:3]
    z = chart(u, *a)
    return any(z == chart(v, *b) for b in permutations(q, 3)
               if all(p[s] == q[t] for s, t in zip(a, b)))


def bezout(a, b):
    if not a:
        return b, 0, 1
    g, x, y = bezout(b % a, a)
    return g, y - (b // a)*x, x


def marked(u, a):
    # Move a to infinity. The remaining affine roots determine the vector.
    if a is None:
        roots = [-x for x in u if x is not None]
    else:
        roots = [zero if x is None else one/(a-x) for x in u if x != a]
    r = len(roots)
    if not r:
        return [one]
    mean = sum(roots, zero)/G(r)
    c = factors((one, mean-x) for x in roots)
    g, b = 0, one
    for i, x in enumerate(c):
        if i and x != zero:
            g, s, t = bezout(g, i)
            b = b**s * x**t
    return [x/b**(i//g if g else 0) for i, x in enumerate(c)][::-1]


def signature(u):
    v = [marked(u, a) for a in u]
    out = []
    for j in range(len(u)*(len(u)-1)+1):
        values = [sum((x * G(j)**i for i, x in enumerate(w)), zero) for w in v]
        row = factors((one, -z) for z in values)
        assert all(not z.y for z in row)
        out.append([str(z.x) for z in row])
    return out

def examples():
    # Multiplicities, including several equal, on every stratum through degree 6.
    for d in range(2, 7):
        xs = [tuple(map(G, entries(p))) for p in partitions(d, d)]
        yield from product(xs, xs)
    for d in (2, 3, 4, 5, 7):
        # All directions from 0 to d-1 fail.
        u = (None,) + tuple(G(Q(-1, j)) for j in range(1, d))
        yield u, tuple(map(move, u))
    for u in special():
        yield u, tuple(map(move, u))
        yield u, tuple(G(i) for i in range(len(u)))
    for d in (8, 11, 16, 32):
        yield (I, -I)*(d//2)+(zero,)*(d % 2), None


def special():
    yield (I, -I)
    yield (None, I, -I)
    yield (I, -I, I, -I)
    yield (I, -I, one, -one)
    yield (zero, None, I, -I)
    yield (I, -I, G(2), G(3))
    yield (I, -I, G(0, 2), G(0, -2))
    yield (one, I, -I, G(2, 1), G(2, -1))
    yield (I, -I, G(1, 2), G(1, -2), I, -I)
    yield (None, zero, None, one, I, -I)
    yield (zero, zero, G(Q(-1, 2)), None, G(0, 2), G(0, -2))
    yield (G(2),)*3 + (I, -I)*2


def coeffs(u, monic, scale):
    b = form(u)
    if monic:
        assert b[0] == 1
        return list(map(str, b[1:]))
    return [str(scale*x) for x in b]


def law(h, s):
    r = sum(h[1:])
    return (r-2)*r+s


def inspect(u, v, b, key, monic):
    expect = vertex(u)
    del expect["factors"]
    for k, x in expect.items():
        assert v[k] == x, (k, u, v, x)
    if monic:
        b = ["1"] + b
    assert v["coefficients"] == b
    assert v["shear"] == normalize(list(map(Q, b)))[0]
    m = Counter(u).values()
    sizes = Counter(m)
    assert v["blocks"] == [dict(multiplicity=i, count=n) for i, n in sorted(sizes.items())]
    dim = None
    if v["incoming"]:
        dim = max(m)-2 if len(m) == 2 else 0
    assert v["sourceDimension"] == dim
    full = list(range(1, len(u)+1))
    assert v["relationLaw"] == law(full+[len(u)], expect["presentation"])
    assert v["outputLaw"] == law(full+[1], expect["presentation"])
    if key:
        assert v["signature"] == signature(u), (u, v)
    else:
        assert "signature" not in v


def cases(monic, key):
    xs = list(special())
    if key:
        tests = [(u, None) for u in xs]
        tests += [(u, tuple(map(move, u))) for u in xs[:7]]
        tests += [(tuple(map(G, range(d))), None) for d in range(2, 7)]
    elif monic:
        tests = [(u, tuple(G(i) for i in range(len(u)))) for u in xs]
        tests += [(u, tuple(x+G(Q(2, 3)) for x in u)) for u in xs if None not in u]
    else:
        tests = list(examples())
    return [(u, v) for u, v in tests if not monic or (None not in u and None not in (v or ()))]


def check(monic, key):
    flag = ("--monic" if monic else "--form") + ("-key" if key else "") + "-jsonl"
    tests = cases(monic, key)
    data = []
    for u, v in tests:
        a = coeffs(u, monic, Q(-2, 3))
        data.append(a if v is None else [a, coeffs(v, monic, Q(5, 7))])
    bad = [[], [1], ["hi", 0, 0], [1, "1/0", 1], [[1, 0, 0], [2, 3, 4, 5]],
           [[1, 2, 3]]*3, [[1, 2, 3], None], [0, "-1/2/3", 2]]
    if not monic:
        bad += [[0, 0, 0], [[1, 0, 1], [0, 0, 0]], [1, 1]]
    result = list(query(flag, data+bad+[data[0]]))
    assert result[-1] == result[0]
    assert all("error" in row for row in result[len(tests):-1])
    rows = 0
    for (u, v), xy, r in zip(tests, data, result):
        d = len(u)
        full = list(range(1, d+1))
        assert r["degree"] == d and r["relation"] == full+[d] and r["output"] == full+[1]
        assert r["classes"] == (d if d <= 3 else "continuum")
        assert r["modality"] == max(d-3, 0)
        inspect(u, r["source"], xy if v is None else xy[0], key, monic)
        rows += (d*(d-1)+1)*(1+(v is not None)) if key else 0
        if v is None:
            assert "target" not in r
            continue
        inspect(v, r["target"], xy[1], key, monic)
        same = equivalent(u, v)
        assert r["same"] == same, (u, v, r)
        if key:
            assert same == (r["source"]["signature"] == r["target"]["signature"])
        for a, b, edge, le in [(u, v, "arrow", "forward"), (v, u, "reverseArrow", "backward")]:
            step = vertex(b)["kind"] in vertex(a)["targets"]
            assert r[edge] == step
            assert r[le] == (same or step or vertex(b)["kind"] == "P")
    return len(tests), len(bad), rows


def main():
    counts = [check(m, k) for m, k in product([False, True], repeat=2)]
    forms, invalid, rows = map(sum, zip(*counts))
    print(f"Binary forms passed {forms} queries, {invalid} invalid inputs, {rows} exact signature rows.")


if __name__ == "__main__":
    main()
