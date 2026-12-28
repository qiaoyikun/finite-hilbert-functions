"""Check simple-root equations and marked models against exact factorizations.

Construct normalized marked polynomials directly over Q(i). Use every
root, including nonrational ones, and verify the integral tables where
a rational root was selected by the query.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm

from check_binary import entries, partitions
from check_binary_tables import check_side, normalize
from check_forms import G, I, coeffs, factors, marked, move, one, special, zero
from check_tables import query


def vectors(u):
    d = len(u)
    marks = {}
    for a in set(u):
        p = marked(u, a)
        marks[a] = tuple(p + [zero]*(d+1-len(p)))
    return [marks[a] for a in u]


def evaluate(p, z):
    a = zero
    for x in reversed(p):
        a = a*z+x
    return a


def separate(u):
    v = vectors(u)
    bound = comb(len(set(u)), 2)*(len(u)-1)
    for a in range(bound+1):
        xs = [evaluate(p, G(a)) for p in v]
        if len(set(xs)) == len(set(v)):
            return a, list(zip(xs, v))
    raise AssertionError(u)


def rational(xs):
    assert all(not x.y for x in xs)
    return [str(x.x) for x in xs]


def by_multiplicity(u, items):
    groups = {}
    sizes = Counter(u)
    for point, (z, _) in zip(u, items):
        groups.setdefault(sizes[point], set()).add(z)
    return sorted(groups.items())


def verify(u, out):
    a, items = separate(u)
    w = dict(items)
    n, d = len(w), len(u)
    assert (out["degree"], out["point"], out["markedClasses"]) == (d, a, n)
    q = factors((-x, one) for x in w)
    assert out["equation"] == rational(q)
    expected = []
    for m, roots in by_multiplicity(u, items):
        c = factors((-x, one) for x in roots)
        expected.append(dict(multiplicity=m, classes=len(roots), equation=rational(c)))
    assert out["factors"] == expected
    if len(set(u)) <= 4:
        assert any(row["classes"] == 1 for row in expected)
    if d <= 4:
        assert all(row["classes"] == 1 for row in expected)
    traces = []
    for k in range(n):
        c = [zero]*(d+1)
        for x, v in items:
            c = [y + z*x**k for y, z in zip(c, (one,) + v[:-1])]
        traces.append(c)
    assert out["traces"] == list(map(rational, traces))
    for x, v in w.items():
        assert evaluate(q, x) == zero
        # Synthetic division gives Q(T)/(T-x).
        b = [one]
        for y in q[-2:0:-1]:
            b.append(y+x*b[-1])
        col = [sum((y*z for y, z in zip(r, reversed(b))), zero) for r in zip(*traces)]
        assert col[0] != zero
        assert tuple(z/col[0] for z in col[1:]) + (zero,) == v
    return w


def integral(d, b, tables):
    shear, c = normalize(b)
    assert (tables["degree"], tables["kind"], tables["shear"]) == (d, "form-tables", shear)
    m = lcm(*(x.denominator for x in c))
    r = [x*m**j for j, x in enumerate(c, 1)]
    assert tables["multiplier"] == m and tables["scaled"] == r
    return sum(check_side(tables[side], r, side == "relation") for side in ("relation", "output"))


def cases():
    for d in range(2, 6):
        for p in partitions(d, d):
            yield tuple(map(G, entries(p)))
    for u in special():
        if len(u) <= 6:
            yield u
    yield (I, -I, one, G(2), G(3))
    yield (None, one, zero, G(2), G(-3))
    yield (one, zero, G(2), G(-3), G(4))
    yield (G(2),)*5+(G(-1),)
    yield (G(1), G(-2)) + 2*(G(3), G(0))
    yield (G(1), G(-2), G(3), G(0))*2
    yield (G(2), G(3), G(5), G(-2), G(1)) + (G(1), G(-2))


def check(monic, tables):
    flag = ("--monic-model" if monic else "--form-model") + ("-tables" if tables else "") + "-jsonl"
    good, bad = [], [[], [1], ["bad", 1, 2], [[1, 0, 1], "1/0"], [[0, 0, 0], []]]
    if not monic:
        bad += [[0, 0, 0], [0, 0, 0, 0], [1, 1]]
    for idx, u in enumerate(cases()):
        if monic and None in u:
            continue
        c = coeffs(u, monic, Q(-2, 3))
        _, items = separate(u)
        w = dict(items)
        possible = sorted(x.x for x in w if not x.y)
        default = None
        for m, roots in by_multiplicity(u, items):
            if len(roots) == 1:
                z, = roots
                assert not z.y
                if default is None:
                    default = z.x
                if idx % 2 == 0 or len(w) > 1:
                    good.append(([c, {"multiplicity": m}], u, z.x))
            elif idx % 3 == 0:
                bad.append([c, {"multiplicity": m}])
        if idx % 4 == 0:
            bad.append([c, {"multiplicity": len(u)+1}])
            missing = set(range(1, len(u)+1)) - set(Counter(u).values())
            if missing:
                bad.append([c, {"multiplicity": min(missing)}])
        if not tables or default is not None or not possible:
            good.append((c, u, default))
        if not monic and not tables and idx % 2 == 0:
            v = tuple(map(move, u))
            good.append((coeffs(v, False, Q(5, 7)), u, default))
        if len(w) > 1 and (tables or idx % 3 == 0):
            for r in possible:
                good.append(([c, str(r)], u, r))
        if idx % 6 == 0:
            bad.append([c, next(i for i in range(len(w)+1) if i not in possible)])
    records = list(query(flag, [x for x, _, _ in good] + bad))
    levels = roots = gaussian = marks = products = 0
    for (_, u, z), out in zip(good, records):
        d = len(u)
        w = verify(u, out)
        levels += len(out["factors"])
        roots += len(w)
        gaussian += sum(x.y != 0 for x in w)
        if z is None:
            assert not (set(out) & {"root", "vector", "form", "tables"})
            continue
        v = w[G(z)]
        assert out["multiplicity"] == d-max(i for i, a in enumerate(v) if a != zero)
        assert out["root"] == str(z) and out["vector"] == rational(v)
        b = [v[d-j].x / Q(comb(d, j)) for j in range(d+1)]
        assert out["form"] == list(map(str, b))
        marks += 1
        assert ("tables" in out) == tables
        if tables:
            products += integral(d, b, out["tables"])
    for row in records[len(good):]:
        assert set(row) == {"error"}, row
    return len(good), len(bad), levels, roots, gaussian, marks, 2*marks if tables else 0, products


def main():
    stats = [check(m, t) for m, t in product([False, True], repeat=2)]
    counts = tuple(map(sum, zip(*stats)))
    print("Verified %d models, %d rejections, %d factors, %d roots (%d nonrational), "
          "%d rational recoveries, %d integral tables and %d products." % counts)


if __name__ == "__main__":
    main()
