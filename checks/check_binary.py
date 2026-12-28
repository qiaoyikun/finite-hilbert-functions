"""Compare the split binary calculator with an independent exact rank test.

Try bijections of the distinct points only. A projectivity through at
least three pairs exists if the matrix of [1, x, y, xy] has rank < 4.
Any rank-one bilinear equation is a union of a vertical and a horizontal
line, which can meet such a graph in at most two points.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

from check_tables import query
from check_tangent import echelon


def partitions(d, limit):
    if not d:
        yield ()
    for i in range(min(d, limit), 0, -1):
        for tail in partitions(d-i, i):
            yield (i,) + tail


def entries(shape):
    return tuple(Q(x) for x, count in enumerate(shape) for _ in range(count))


def identifications(u, v):
    a, b = Counter(u), Counter(v)
    if sorted(a.values()) != sorted(b.values()):
        return []
    out = []
    for values in permutations(b):
        table = dict(zip(a, values))
        if any(a[x] != b[y] for x, y in table.items()):
            continue
        if len(a) >= 4:
            rows = (dict(enumerate((1, x, y, x*y))) for x, y in table.items())
            if len(echelon(rows)) == 4:
                continue
        out.append(tuple(table[x] for x in u))
    return sorted(out)


def vertex(u):
    counts, d = Counter(u).values(), len(u)
    n = len(counts)
    if n == 1:
        kind, incoming, targets = "P", d//2, []
    elif n == 2:
        kind, targets = f"B{min(counts)}", ["P"]
        incoming = {1: 0, 2: 1}.get(max(counts), "continuum")
    else:
        kind, incoming = "top", 0
        targets = [f"B{k}" for k in sorted({min(c, d-c) for c in counts})]
    return dict(factors=list(map(str, u)), kind=kind, distinct=n, presentation=min(n, 3),
                maximal=n >= min(d, 3), incoming=incoming, outgoing=len(targets), targets=targets)


def check(u, v, record):
    d = len(u)
    full = list(range(1, d+1))
    assert record["degree"] == d
    assert record["relation"] == full+[d] and record["output"] == full+[1]
    assert record["classes"] == (d if d <= 3 else "continuum")
    assert record["modality"] == max(0, d-3)
    a = vertex(u)
    assert a == record["source"], (a, record)
    expected = identifications(u, u if v is None else v)
    got = [tuple(map(Q, w)) for w in record["identifications"]]
    assert expected == got, (u, v, expected, got)
    if v is None:
        assert record["symmetries"] == len(got) > 0
        return
    b = vertex(v)
    assert b == record["target"]
    assert record["same"] == bool(expected)
    for x, y, arrow, le in [(a, b, "arrow", "forward"), (b, a, "reverseArrow", "backward")]:
        step = y["kind"] in x["targets"]
        assert record[arrow] == step, (u, v, record)
        assert record[le] == (bool(expected) or step or y["kind"] == "P")


def cases():
    for d in range(2, 7):
        us = [entries(s) for s in partitions(d, d)]
        yield from product(us, [None] + us)
    for shape in [(3, 2, 1, 1), (1, 1, 2, 4), (7, 1), (4, 4), (1, 3, 5, 7),
                  (16, 8, 4, 2, 1, 1), (64,), (32, 32), (41, 21, 2)]:
        u = entries(shape)
        yield u, None
        yield u, tuple((3*x-7)/(2*x+1) for x in reversed(u))
    for values in [(-1, 0, 1, Q(1, 3)), (-2, -1, 1, 2), (0, 1, 2, 4, 7),
                   (0, 2, 5, 8, 13, 21), (Q(-3, 7), Q(2, 5), 19, 37, 82),
                   (0, 1, 2, 10**24, Q(10**48+1, 10**17))]:
        u = tuple(map(Q, values))
        yield u, None
        yield u, tuple((2*x+1)/(3*x+2) for x in reversed(u))
        yield u, u[:-1] + (u[-1] + Q(1, 23),)
    yield tuple(map(Q, (1, 2, 3, 4))), tuple(map(Q, (1, 2, 3, 5)))
    yield tuple(map(Q, (1, 2, 3, 4))), tuple(map(Q, (1, 1, 2, 3)))


def main():
    tests = list(cases())
    data = [list(map(str, u)) if v is None else [list(map(str, u)), list(map(str, v))]
            for u, v in tests]
    malformed = [[], [2], [1, "2/0"], [0, "1/2/3"], [[1, 2], [1, 2, 3]],
                 [[0, 1]]*3, [[1, 2], None], ["abc", 0]]
    batches = list(query("--binary-jsonl", data + malformed + [[1, 2, 3]]))
    for (u, v), record in zip(tests, batches):
        check(u, v, record)
    for record in batches[len(data):-1]:
        assert set(record) == {"error"}, record
    assert batches[-1]["symmetries"] == 6
    print(f"Verified {len(data)} split binary inputs through degree 64, "
          f"{len(malformed)} malformed inputs and recovery.")


if __name__ == "__main__":
    main()
