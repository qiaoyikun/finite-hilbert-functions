"""Check the cubic-pencil calculator with Jacobians and rational linear algebra."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

from check_quartic import reference as quartic
from check_tables import query, unpack
from check_tangent import orbit_dimension

H = (1, 2, 3, 2)


def jacobian(x, y):
    # Take the Jacobian of the two binomial cubics, divided by nine.
    q = [Q(0)] * 5
    for i, j in product(range(3), repeat=2):
        q[i+j] += comb(2, i)*comb(2, j)*(x[i]*y[j+1] - x[i+1]*y[j])
    k = sum((-1)**i*comb(3, i)*x[i]*y[3-i] for i in range(4))/6
    return [q[i]/comb(4, i) for i in range(5)] + [k]


def reference(coordinates):
    a, b, c, d, e, k = coordinates
    assert a*e-4*b*d+3*c**2 == 3*k**2
    if not any(coordinates):
        return None
    label = quartic(coordinates[:5])[0]
    if label == "P":
        return "P", "P", ["T", "D+", "D-"], []
    if label == "T":
        return "T", "T", "all regular", ["P"]
    if not k:
        return "R(infinity)", "R(infinity)", [], ["T"]
    t = -(a*c*e + 2*b*c*d - a*d*d - b*b*e - c**3)/k**3
    if label == "D":
        assert abs(t) == 1
        return ("D+" if t == 1 else "D-", "D-" if t == 1 else "D+",
                [f"R({t})"], ["P"])
    targets = ["T"]
    if abs(t) == 1:
        targets.append("D+" if t == 1 else "D-")
    return f"R({t})", f"R({-t})", [], targets


def check_table(record):
    label = record["label"]
    basis, mul = unpack(H, record)
    p = orbit_dimension(H, label, lambda *_: (basis, mul))
    for i, j, k in [(0, 0, 2), (0, 1, 3), (1, 1, 4), (0, 2, 5), (1, 2, 6)]:
        assert mul[i, j] == {k: 1}, record
    cols = [mul[0, 2], mul[1, 2], mul[0, 4], mul[1, 4]]
    rows = [[Q(z.get(i, 0)) for z in cols] for i in (5, 6)]
    assert reference(jacobian(*rows))[0] == label, record
    return p


def tests():
    rng = Random(61232)
    for x in product([0, 1], repeat=8):
        yield list(x[:4]), list(x[4:])
    for _ in range(180):
        yield tuple([rng.randint(-3, 3) for _ in range(4)] for _ in range(2))
    # Standard representatives and transformations of both bases.
    for t in [0, 1, -1, Q(3, 7), Q(-(10**37+13), 10**19+9)]:
        yield [1, Q(2, 3), 0, 0], [0, Q(t, 3), Q(-1, 2), 1]
    yield [1, 0, 0, -2], [0, 1, 0, 0]
    yield [1, 0, 0, 0], [0, 0, 0, 1]
    yield [0, 1, 0, 0], [0, 0, 1, 0]
    yield [1, 2, 3, 4], [-3, -6, -9, -12]


def main():
    rows = []
    for a, b in tests():
        rows.append((a, b))
        rows.append(([x+2*y for x, y in zip(a, b)], b))
        rows.append((b[::-1], a[::-1]))
    bad = [[], [0]*7, [0]*9, [0]*7+["1/0"], [[1]*3, [1]*5], [True]*8, ["1/2/3"]*8]
    data = []
    for i, pair in enumerate(rows):
        a, b = ([str(c) if isinstance(c, Q) else c for c in v] for v in pair)
        data.append(a+b if i % 2 else [a, b])
    answers = query("--cubic-pencil-jsonl", data+bad)
    tables = {}
    rejected = 0
    for i, (a, b) in enumerate(rows):
        out = next(answers)
        coords = jacobian(list(map(Q, a)), list(map(Q, b)))
        ref = reference(coords)
        if i % 3 == 0:
            first = ref
        assert ref == first
        if ref is None:
            rejected += 1
            assert out == {"kind": "rank-deficient"}, out
            continue
        label, partner, src, tgt = ref
        assert out["kind"] == "cubic-pencil" and out["label"] == label, (a, b, out, ref)
        assert out["opposite"] == partner
        assert out["quartic"] == quartic(coords[:5])[0]
        assert list(map(Q, out["coordinates"])) == coords
        assert out["targets"] == tgt and out["sources"] == src
        assert out["incoming"] == ("continuum" if src == "all regular" else len(src))
        assert out["outgoing"] == len(tgt)
        tab = out["table"]
        assert tab["label"] == label
        if label not in tables:
            tables[label] = (tab, check_table(tab))
        previous, p = tables[label]
        assert tab == previous
        assert (out["presentation"], out["law"], out["derivations"]) == (p, 35+p, 14-p)
    for _ in bad:
        assert "error" in next(answers)
    assert {"P", "T", "D+", "D-", "R(0)", "R(infinity)", "R(1)", "R(-1)"} <= set(tables)
    print(f"Passed {len(rows)} cubic matrices, including {rejected} rank defects, "
          f"{len(tables)} distinct integral tables and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    main()
