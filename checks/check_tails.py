"""Check the affine classifier and the integral tables on long binary tails.

The test uses factor lists with known multiplicities. Some include
irreducible quadratics over Q. Compare two split lists by enumerating
affine maps and check the normalized coefficients by their weights.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb, gcd, lcm

from check_tables import query, unpack


def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def product(roots, quadratics=()):
    p = [Q(1)]
    for x in roots:
        p = mul(p, [-x, 1])
    # Each entry c gives a pair of conjugate roots of X²+c.
    for c in quadratics:
        assert c > 0
        p = mul(p, [c, 0, 1])
    return p


def move(a, shift, weight, scale):
    p = [Q(0)]
    for t in reversed(a):
        p = mul(p, [shift, weight])
        p[0] += t
    return [x*scale for x in p[:-1]]


def trim(a):
    p = list(a)
    while p and not p[-1]:
        p.pop()
    return p


def centered(a):
    p = trim(a)
    r = len(p)-1
    if r < 1:
        return [Q(1)] if p else []
    return move(p, -p[-2]/(r*p[-1]), 1, 1/p[-1])


def same_weights(a, b):
    p, q = centered(a), centered(b)
    if len(p) != len(q) or list(map(bool, p)) != list(map(bool, q)):
        return False
    w = {i: x/y for i, (x, y) in enumerate(zip(reversed(p), reversed(q))) if i and x}
    return all(w[i]**(j//gcd(i, j)) == w[j]**(i//gcd(i, j)) for i, j in permutations(w, 2))


def match_roots(u, v):
    if len(u) != len(v) or len(set(u)) != len(set(v)):
        return False
    if len(set(u)) < 2:
        return True
    x, y = sorted(set(u))[:2]
    for b, c in permutations(set(v), 2):
        if Counter(b+(t-x)*(c-b)/(y-x) for t in u) == Counter(v):
            return True
    return False


def expected(d, zero, multiplicities):
    n = d-2
    r = sum(multiplicities)
    if zero:
        return "O", 0, 1, 0, []
    if r == 0:
        return "B0", 1, n, 0 if n else None, ["O"]
    if len(multiplicities) == 1:
        incoming = {1: 0, 2: 1}.get(n, 2 if (n, r) == (3, 2) else "continuum")
        return f"B{r}", 2, incoming, max(0, r-2, n-r-1) if incoming else None, ["B0"]
    children = sorted(set(multiplicities) | {r})
    return "A", 3, 0, None, [f"B{j}" for j in children]


def check_vertex(d, e, a, multiplicities, v):
    n = d-2
    r = sum(multiplicities)
    zero = not any(a)
    kind, level, incoming, dim, targets = expected(d, zero, multiplicities)
    assert (v["kind"], v["level"], v["incoming"], v["sourceDimension"]) == (kind, level, incoming, dim)
    assert v["degree"] == (None if zero else r)
    assert v["distinct"] == (None if zero else len(multiplicities))
    assert v["blocks"] == [{"multiplicity": j, "count": k}
                           for j, k in sorted(Counter(multiplicities).items())]
    assert v["targets"] == targets and v["outgoing"] == len(targets)
    assert v["maximal"] == (incoming == 0)
    rank = d*(d+1)//2 + e-d
    assert v["presentation"] == e-d+1+level
    assert v["law"] == v["presentation"] + rank*(rank-2)
    parameter = None
    if d == 5 and r == 3 and kind == "A":
        q, p, _, _ = centered(a)
        parameter = str(-4*p**3/(27*q**2)) if q else "infinity"
        assert ("B2" in targets) == (parameter == "1")
    assert v["parameter"] == parameter, (a, v["parameter"], parameter)
    b = [Q(x) for x in v["canonical"]]
    assert len(b) == n+1 and trim(b) == centered(b)
    assert same_weights(a, b), (a, b)
    assert kind == "A" or b == [Q(not zero and i == r) for i in range(n+1)]
    return b


def check_comparison(data, same):
    x, y = data["source"], data["target"]
    assert data["same"] == same == (x["canonical"] == y["canonical"])
    for a, b, order, edge in ((x, y, "forward", "arrow"), (y, x, "backward", "reverseArrow")):
        cover = b["kind"] in a["targets"]
        reaches = same or cover or b["kind"] == "O" or (a["kind"] != "O" and b["kind"] == "B0")
        assert data[edge] == cover and data[order] == reaches
        if cover:
            assert a["law"] == b["law"]+1
    if same:
        assert x == y


def check_header(d, e, data):
    assert data["d"] == d and data["e"] == e
    assert data["hilbert"] == list(range(1, d+1)) + [1]*(e-d+1)
    assert data["classes"] == {2: 2, 3: 3, 4: 5}.get(d, "continuum")
    assert data["modality"] == max(0, d-4)


def check_table(d, e, a, sizes, v):
    b = check_vertex(d, e, a, sizes, v)
    t = [x / comb(d-2, i) for i, x in enumerate(b)]
    m = lcm(*(x.denominator for x in t))
    z = [m*x for x in t]
    assert v["multiplier"] == m and v["scaled"] == z
    assert v["table"]["label"] == v["kind"]
    basis, table = unpack(list(range(1, d+1))+[1]*(e-d+1), v["table"])
    x, y = sorted(set(basis) - {k for value in table.values() for k in value})
    words = {}
    for i in range(1, e+1):
        for j in range((i if i < d else 0)+1):
            k, *tail = [x]*(i-j)+[y]*j
            for g in tail:
                (k, c), = table[k, g].items()
                assert c == 1
            words[i-j, j] = k
    assert len(words) == len(basis) and set(words.values()) == set(basis)
    for (p, q), (u, v) in combinations_with_replacement(words, 2):
        i, j = p+u, q+v
        target = {}
        if (i, j) in words:
            target = {words[i, j]: 1}
        elif j >= 2 and i+j == d and z[j-2]:
            target = {words[e, 0]: z[j-2]}
        assert table[words[p, q], words[u, v]] == target, (d, e, b, p, q, u, v)
    return len(basis)*(len(basis)+1)//2


def cases():
    for coefficients in ([1, 0, 0, 1], [1, -3, 0, 1], [0, 1, 0, 1]):
        yield 5, list(map(Q, coefficients)), [1, 1, 1]
    yield 5, list(map(Q, [2, -3, 0, 1])), [1, 2]
    for d in range(2, 10):
        yield d, [Q(0)], []
        yield d, [Q(7, 11)], []
        for r in range(1, d-1):
            for xs in ([Q(-3, 2)]*r, [Q(i, i+1) for i in range(r)],
                       [Q(i//2) for i in range(r)]):
                yield d, product(xs), list(Counter(xs).values())
        for k in range(1, (d-2)//2+1):
            t = d-2-2*k
            yield d, product([Q(2, 3)]*t, [Q(1, 2)]*k), ([t] if t else []) + [k, k]
    for t, xs in [(0, [1, 2, 2]), (3, [1, 1, 2]), (6, [1, 3, 4, 4, 4])]:
        yield 2+2*len(xs)+t, product([0]*t, xs), ([t] if t else []) + list(Counter(xs).values())*2


def main():
    pairs = []
    for d in range(2, 8):
        roots = [v for k in range(d-1)
                 for v in combinations_with_replacement([Q(-1), Q(0), Q(1, 2), Q(2)], k)]
        for i, u in enumerate(roots):
            pairs.append((d, d+i%3+1, u, tuple(2-3*t for t in u)))
            pairs.append((d, d+i%3+1, u, roots[(i*7+1) % len(roots)]))
    bad_roots = [[4, 4, []], [2, 5, [1]], [3, 5, [], [1, 1]], [3, 4, ["x"]]]
    inputs = [[d, e, list(map(str, u)), list(map(str, v))] for d, e, u, v in pairs]
    results = list(query("--tail-roots-jsonl", inputs+bad_roots))
    for (d, e, u, v), data in zip(pairs, results):
        check_header(d, e, data)
        for xs, name in [(u, "source"), (v, "target")]:
            check_vertex(d, e, product(xs), list(Counter(xs).values()), data[name])
        check_comparison(data, match_roots(u, v))
    assert all(set(row) == {"error"} for row in results[len(pairs):])

    tests = list(cases())
    comparisons = []
    for d, a, mult in tests:
        comparisons.append((d, d+3, a, mult, move(a, Q(5, 3), Q(-3, 7), Q(11, 5)), mult))
        for j in range(-1, d-1):
            comparisons.append((d, d+1, a, mult, [Q(0)]*max(0, j)+[Q(j >= 0)], [j] if j > 0 else []))
    for r in [12, 24, 40]:
        p = product([0]*r, [])
        comparisons.append((r+2, r+5, p, [r], [Q(1)]+[Q(0)]*(r-1)+[Q(1)], [1]*r))
    bad = [[], {}, [-1, 3, [1]], [1, 2, [1]], [2, 2, [0]], [6, 4, [0]],
           [2, 3, []], [2, 3, [0, 1]], [3, 5, [0], ["1/0"]], [2, 3, [1], [1], [1]],
           [4, 5, ["1/2.3"]], [4, 6, [True]], [4, 5, 7], [4, 5, [0], []]]
    inputs = [[d, e, list(map(str, a)), list(map(str, b))] for d, e, a, _, b, _ in comparisons]
    results = list(query("--tail-jsonl", inputs+bad))
    for (d, e, a, sizes, b, other), data in zip(comparisons, results):
        check_header(d, e, data)
        check_vertex(d, e, a, sizes, data["source"])
        check_vertex(d, e, b, other, data["target"])
        check_comparison(data, same_weights(a, b))
    assert all(set(row) == {"error"} for row in results[len(inputs):])
    print(f"Checked {len(pairs)} root pairs, {len(comparisons)} polynomial pairs and "
          f"{len(bad)+len(bad_roots)} malformed inputs.")

    products = 0
    small = [(d, a, m) for d, a, m in tests if d <= 8]
    inputs = [[d, d+2, list(map(str, a)), list(map(str, move(a, 1, 2, -2)))] for d, a, _ in small]
    for (d, a, sizes), data in zip(small, query("--tail-tables-jsonl", inputs)):
        check_comparison(data, True)
        products += 2*check_table(d, d+2, a, sizes, data["source"])
    roots = [(d, v) for d in range(2, 8) for k in range(d-1)
             for v in combinations_with_replacement([Q(1, 2), Q(0)], k)]
    inputs = [[d, d+1, list(map(str, v))] for d, v in roots]
    for (d, xs), data in zip(roots, query("--tail-roots-tables-jsonl", inputs)):
        products += check_table(d, d+1, product(xs), list(Counter(xs).values()), data["source"])
    print(f"Checked {2*len(small)+len(roots)} canonical integral tables and {products} products.")


if __name__ == "__main__":
    main()
