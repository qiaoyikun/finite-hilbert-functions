"""Compare rank queries with a direct census using odd block sizes.

Use unordered lists of Jordan partitions in the finite cases. For larger
inputs compare with Euler's recurrence and verify rejection and recovery.
"""
from itertools import product

from check_regular import euler, partitions
from check_tables import query


def regular_types(r, has_positive):
    """Enumerate all possible residual types in the finite range."""
    seen = set()
    for weights in partitions(r, r):
        for labels in product(*(partitions(w, w) for w in weights)):
            dependent = not labels or len(labels) == 1 and all(k == 1 for k in labels[0])
            if has_positive or not dependent:
                seen.add(tuple(sorted(labels)))
    return len(seen)


def census(n):
    sizes = {}
    for cost in range(n+1):
        for blocks in partitions(cost, cost):
            if any(t % 2 == 0 for t in blocks):
                continue
            r = n-cost
            # A block of odd size s has normal rank s-1 and uses all
            # s variables for s > 1. A singleton uses none.
            b = r + sum(t-1 for t in blocks)
            m = r + sum(t for t in blocks if t > 1)
            w = regular_types(r, any(t > 1 for t in blocks)) if r < 4 else 1
            if not w:
                continue
            # For r >= 4 the r distinct roots realize dimension r-3.
            for key in product((r, None), (m, None)):
                i = (n, b) + key
                count, dim = sizes.get(i, (0, 0))
                sizes[i] = count+w, max(dim, r-3)
    return sizes


def direct(residual):
    for n in range(16):
        lookup = census(n)
        options = [None] + list(range(n+2))
        for b, r, m in product(range(n+2), options[1:] if residual else [None], options):
            key = n, b, r, m
            yield key, lookup.get(key, (0, None))


def large():
    p = euler(300)
    for d, r in product((12, 25, 50, 100, 150, 200, 300), range(4)):
        b = 2*d+r
        n = b+d
        w = (1, 1, 3, 6)[r]
        # Every partition fits, and with at least d/2 positive parts
        # deleting a full column leaves an unrestricted partition.
        yield (n, b, r, None), (w*p[d], 0)
        yield (n, b, r, b+1), (w, 0)
        for a in ((d+1)//2, d-1, d):
            yield (n, b, r, b+a), (w*p[d-a], 0)
    yield (20000004, 20000002, 4, None), (1, 1)
    yield (20000004, 20000002, 4, 20000003), (1, 1)
    yield (20000004, 20000002, 4, 20000002), (0, None)


def check(residual):
    tests = list(direct(residual))
    if residual:
        tests.extend(large())
    inputs = [[v for v in key if v is not None] for key, _ in tests]
    bad = [[], [1], [3, 2, 1, 0, 0], [3, -1, 0], ["8", 3, 2],
           [True, 3, 2], [4, 2, 0.5], None, {}]
    bad.append([3, 2] if residual else [3, 2, 1, 0])
    recover = [22, 16, 2, 18] if residual else [8, 5, 6]
    flag = "--residual-count-jsonl" if residual else "--rank-count-jsonl"
    rows = query(flag, inputs+bad+[recover])
    for (key, (total, dim)), row in zip(tests, rows):
        n, b, r, m = key
        kind = "empty" if total == 0 else "continuum" if dim else "finite"
        expected = dict(n=n, rank=b, residual=r, active=m, kind=kind,
                        classes=None if dim else total, dimension=dim)
        assert row == expected, (key, row, expected)
    for data in bad:
        row = next(rows)
        assert "error" in row, (data, row)
    assert next(rows)["classes"] == (9 if residual else 7)
    print(f"{flag} passed for {len(tests)} inputs, {len(bad)} rejections and recovery.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check(False)
    check(True)
