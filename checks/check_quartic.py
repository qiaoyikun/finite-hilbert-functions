"""Test both quartic calculators independently by root multiplicities.

Use successive polynomial gcds over Q, including the root at infinity.
Reconstruct the form from the table without using the Lean basis order.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb

from check_tables import query, unpack
from check_tangent import echelon, orbit_dimension

H = (1, 2, 3, 4, 1)
K = (1, 2, 3, 4, 4)
SPECIAL = Q(-27, 64)


def trimmed(p):
    while p and not p[-1]:
        p.pop()
    return p


def gcd(p, q):
    while q:
        r = p[:]
        while len(r) >= len(q):
            u = r[-1] / q[-1]
            for j in range(1, len(q)+1):
                r[-j] -= u * q[-j]
            trimmed(r)
        p, q = q, r
    return p


def root_counts(x):
    """Numbers of distinct roots of multiplicity at least 1, 2, ..."""
    p = trimmed([Q(a)*comb(4, i) for i, a in enumerate(x)])
    inf = 5-len(p)
    counts = []
    while len(p) > 1 or inf > 0:
        q = gcd(p, [i*p[i] for i in range(1, len(p))])
        counts.append(len(p)-len(q)+(inf > 0))
        inf -= 1
        p = q
    return counts


def reference(x):
    counts = root_counts(x)
    if counts == [1, 1, 1, 1]:
        return "P", 2, []
    if counts == [2, 1, 1]:
        return "T", "continuum", ["P"]
    if counts == [2, 2]:
        return "D", 1, ["P"]
    assert counts in ([3, 1], [4]), (x, counts)
    a, b, c, d, e = map(Q, x)
    i = a*e-4*b*d+3*c*c
    j = a*c*e+2*b*c*d-a*d*d-b*b*e-c**3
    t = -i**3/(64*j*j) if j else "infinity"
    assert (counts == [3, 1]) == (t == SPECIAL)
    return f"R({t})", 0, ["T", "D"] if counts == [3, 1] else ["T"]


def check_table(record):
    basis, mul = unpack(H, record)
    label = record["label"]
    p = orbit_dimension(H, label, lambda *_: (basis, mul))
    # Each product in the returned monomial basis is zero or a scalar
    # multiple of one basis element. Read the two generators from m/m².
    assert all(len(v) <= 1 for v in mul.values())
    x, y = sorted(set(basis)-{k for v in mul.values() for k in v})
    top = set()
    entries = []
    for i in range(5):
        k, *others = [x]*(4-i)+[y]*i
        c = 1
        for j in others:
            if not mul[k, j]:
                c = 0
                break
            (k, a), = mul[k, j].items()
            c *= a
        if c:
            top.add(k)
        entries.append(c)
    assert len(top) == 1
    assert reference(entries)[0] == label, (entries, label)
    return p


def check_relation_table(record):
    """Recover the unique relation by rational elimination on the products."""
    basis, mul = unpack(K, record)
    label = record["label"]
    p = orbit_dimension(K, label, lambda *_: (basis, mul))
    x, y = sorted(set(basis)-{k for v in mul.values() for k in v})
    # Record which combination of the five degree-four words led to
    # every row. A pivot in the last five columns gives a relation.
    rows = []
    for i in range(5):
        first, *others = [x]*(4-i) + [y]*i
        row = {first: 1}
        for j in others:
            nxt = {}
            for k, c in row.items():
                for out, a in mul[k, j].items():
                    nxt[out] = nxt.get(out, 0) + a*c
            row = nxt
        row[len(basis) + i] = 1
        rows.append(row)
    relations = [v for v in echelon(rows) if min(v) >= len(basis)]
    assert len(relations) == 1, (label, relations)
    entries = [Q(relations[0].get(len(basis)+i, 0), comb(4, i)) for i in range(5)]
    assert reference(entries)[0] == label, (entries, label)
    return p


def change(x, r, s, t, u):
    assert r*u != s*t
    # Evaluate the multilinear form on four new basis vectors.
    return tuple(sum(comb(4-i, j)*comb(i, k)*r**(4-i-j)*s**j*t**(i-k)*u**k*x[j+k]
                     for j in range(5-i) for k in range(i+1)) for i in range(5))


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    inputs = list(product((-1, 0, 1), repeat=5))
    forms = [(1, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 1, 0, 0),
             (0, 1, 0, 1, 0), (1, 0, 0, 1, 0), (1, 0, 1, 0, 0),
             (0, -3, 0, 1, 0), (0, 0, 0, 0, -1)]
    forms += [(t, t, 0, 1, 0) for t in
              (SPECIAL, Q(-4, 3), Q(7, 13), Q(7**23, 2**45+1))]
    for x in forms:
        for g in ((1, 0, 0, 1), (0, 1, 1, 0), (2, 3, 5, 7), (1, Q(3, 4), Q(-8, 5), 0)):
            y = change(x, *g)
            assert reference(x) == reference(y)
            inputs.append(tuple(map(str, y)))
    # The last tuple requires the fifth candidate shear.
    inputs.append([0, "1/2", "-1/6", "-1/2", 1])
    bad = [[], [1, 2, 3], [1, 0, "1/0", 0, 0], [1, 1, 0, "nan", 0]]
    check_output("quartic", H, check_table, inputs, bad)
    check_output("quartic-relation", K, check_relation_table, inputs, bad)


def check_output(kind, h, recover, inputs, bad):
    outputs = query(f"--{kind}-jsonl", inputs+bad)
    tables = {}
    for x, answer in zip(inputs, outputs):
        if not any(map(Q, x)):
            assert answer == {"kind": "zero"}
            continue
        label, incoming, targets = reference(x)
        assert answer["kind"] == kind and answer["label"] == label, (x, answer)
        assert answer["incoming"] == incoming and answer["targets"] == targets
        assert answer["outgoing"] == len(targets)
        tab = answer["table"]
        assert tab["label"] == label
        if label not in tables:
            tables[label] = (tab, recover(tab))
        previous, p = tables[label]
        assert tab == previous
        if label == "R(-27/64)":
            # This double root allows a two-term monic representative.
            assert max(abs(c) for _, _, _, c in tab["entries"]) == (1 if h == H else 6)
        d = sum(h)-1
        assert (answer["presentation"], answer["law"], answer["derivations"]) == (
            p, (d-2)*d+p, 2*d-p)
    for _ in bad:
        assert "error" in next(outputs)
    assert {"P", "T", "D", "R(infinity)", "R(0)", "R(-27/64)"} <= set(tables)
    print(f"{kind} passed for {len(inputs)} tuples, {len(tables)} integral tables "
          f"and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    main()
