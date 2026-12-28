"""Check both integer tables attached to any nonzero binary form.

Find the two generators from the support of the product, reconstruct
every basis monomial, and check the entire table against the monic
equation or its dual. Use subset sums independently of Lean's recurrence.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, lcm, prod

from check_tables import query, unpack


def parameters(roots):
    d = len(roots)
    return [sum(map(prod, combinations(roots, i)))/comb(d, i) for i in range(1, d+1)]


def check_side(t, z, relation):
    d = len(z)
    h = list(range(1, d+1)) + [d if relation else 1]
    assert t["hilbert"] == h
    basis, mul = unpack(h, t)
    x, y = sorted(set(basis) - {k for row in mul.values() for k in row})
    words = {}
    for n in range(1, d+1):
        for j in range(n+1):
            if n == d and ((j == 0) == relation):
                continue
            k, *tail = [x]*(n-j)+[y]*j
            for b in tail:
                (k, c), = mul[k, b].items()
                assert c == 1
            words[n-j, j] = k
    assert len(words) == len(basis) and set(words.values()) == set(basis)

    def target(i, j):
        if i+j > d:
            return {}
        if (i, j) in words:
            return {words[i, j]: 1}
        if relation:
            assert (i, j) == (d, 0)
            return {words[d-a, a]: -comb(d, a)*b for a, b in enumerate(z, 1) if b}
        return {words[d, 0]: z[j-1]} if z[j-1] else {}

    for (p, q), (r, s) in combinations_with_replacement(words, 2):
        got = mul[words[p, q], words[r, s]]
        expected = target(p+r, q+s)
        assert got == expected, (h, z, (p, q), (r, s), expected, got)
    return len(basis)*(len(basis)+1)//2


def normalize(b):
    d = len(b)-1
    for s in range(d+1):
        # Taylor coefficients divided by the binomial factors, via
        # binom(d,i) binom(i,j) / binom(d,j) = binom(d-j,i-j).
        t = [sum(comb(d-j, i-j)*b[i]*s**(i-j) for i in range(j, d+1))
             for j in range(d+1)]
        if t[0]:
            return s, [x/t[0] for x in t[1:]]
    raise ValueError("zero form")


def last_chart(d):
    # Product of Y - j X for 0 <= j < d.
    a = [Q(1)]
    for j in range(d):
        a = [x-j*y for x, y in zip([0]+a, a+[0])]
    b = [x/comb(d, i) for i, x in enumerate(a)]
    assert normalize(b)[0] == d
    return b


def check(mode, cases):
    bad = [[], [1], ["bad", 0], ["2/0", 1], [[1], [2]]]
    if mode == "form":
        bad.extend([[1, 0], [0, 0, 0], [0]*9, [0, "1/0", 0]])
    flag = mode+"-tables"
    data = [list(map(str, t)) for t in cases]
    records = list(query("--"+flag+"-jsonl", data+bad))
    count = 0
    for t, result in zip(cases, records):
        if mode == "form":
            s, v = normalize(t)
            assert result["shear"] == s
        else:
            v = parameters(t) if mode == "binary" else t
        assert result["kind"] == flag and result["degree"] == len(v)
        m = lcm(*(x.denominator for x in v))
        z = [m**i*x for i, x in enumerate(v, 1)]
        assert result["multiplier"] == m and result["scaled"] == z, (t, m, z, result)
        count += check_side(result["relation"], z, True)
        count += check_side(result["output"], z, False)
    for r in records[-len(bad):]:
        assert set(r) == {"error"}, r
    print(f"Verified {len(cases)*2} {mode} tables, {count} products and {len(bad)} malformed inputs.")
    return records[:len(cases)]


def main():
    split = [tuple(map(Q, u)) for d in range(2, 6)
             for u in combinations_with_replacement([-2, 0, 1], d)]
    split.extend(tuple(Q(i-2, i+1) for i in range(d)) for d in range(2, 10))
    split.extend([tuple(map(Q, range(10))), (Q(0), Q(0), Q(1), Q(2)),
                  (Q(7, 19), Q(-3, 7), Q(1, 6), Q(1, 6), Q(0))])
    monic = [parameters(t) for t in split]
    monic.extend(tuple(map(Q, v)) for v in product([-1, 0, 1], repeat=3))
    monic.extend([(Q(0),)*(d-1)+(Q(1),) for d in range(2, 9)])
    monic.append((Q(1, 5), Q(7, 10), Q(-13, 5), Q(0), Q(1, 3), Q(0), Q(1, 11)))
    a = check("binary", split)
    b = check("monic", monic)
    forms = [[Q(-5, 3)]+[Q(-5, 3)*x for x in t] for t in monic]
    forms.extend(tuple(map(Q, v)) for v in product([-1, 0, 1], repeat=4) if any(v))
    forms.extend(last_chart(d) for d in range(2, 11))
    forms.extend([[Q(0), Q(1), Q(0), Q(1), Q(0)],
                  [Q(0), Q(0), Q(1), Q(0), Q(-2, 7), Q(0), Q(0)]])
    c = check("form", forms)
    for y, z in zip(b, c):
        assert {**y, "kind": "form-tables", "shear": 0} == z
    print(f"Full and monic tables agree on all {len(b)} rescaled inputs.")
    for x, y in zip(a, b):
        assert {**x, "kind": "monic-tables"} == y
    print(f"Split and monic tables agree on all {len(a)} common inputs.")


if __name__ == "__main__":
    main()
