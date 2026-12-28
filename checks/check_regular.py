"""Check regular diagram rows by direct transitive reduction of the partition order.

For larger inputs use Euler's pentagonal recurrence for the partition numbers.
These computations also exercise the JSON reader and the separate count route.
"""
from functools import lru_cache
from itertools import zip_longest
from math import comb

from check_tables import query


@lru_cache(None)
def partitions(n, limit):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(min(n, limit), 0, -1)
                 for b in partitions(n-a, a))


@lru_cache(None)
def dominates(x, y):
    gap = 0
    for a, b in zip_longest(x, y, fillvalue=0):
        gap += a-b
        if gap < 0:
            return False
    return gap == 0


def above(x, y):
    if not x or not y:
        return not x
    if len(x) == 1:
        return len(y) == 1 and dominates(x[0], y[0])
    a, b = x
    if len(y) == 1:
        return dominates(tuple(i+j for i, j in zip_longest(a, b, fillvalue=0)), y[0])
    c, d = y
    return ((dominates(a, c) and dominates(b, d)) or
            (dominates(a, d) and dominates(b, c)))


def source(args):
    n = args[0]
    if len(args) == 1 and n > 2:
        return ()
    m = args[-1] if len(args) == 2 else 1
    return tuple(sorted(((m,), (n-m,))))


def reference(args):
    n = args[0]
    m = args[-1] if len(args) == 2 else 1
    vertices = {(p,) for p in partitions(n, n) if len(p) < n}
    vertices.update(tuple(sorted((p, q))) for p in partitions(m, m)
                    for q in partitions(n-m, n-m))
    vertices.add(source(args))
    lower = {x: {y for y in vertices if x != y and above(x, y)} for x in vertices}
    return {x: ys.difference(*(lower[y] for y in ys)) for x, ys in lower.items()}


def label(x):
    assert isinstance(x, list) and len(x) <= 2
    for p in x:
        assert isinstance(p, list) and p and all(type(a) is int and a > 0 for a in p)
        assert p == sorted(p, reverse=True)
    return tuple(map(tuple, x))


def unpack(rows):
    result = {}
    for name, targets in rows:
        x = label(name)
        assert x not in result, name
        result[x] = set(map(label, targets))
        assert len(result[x]) == len(targets), (name, targets)
    return result


def euler(N):
    p = [1]
    for i in range(1, N+1):
        total, k = 0, 1
        while k*(3*k-1)//2 <= i:
            for j in (k*(3*k-1)//2, k*(3*k+1)//2):
                if j <= i:
                    total += p[i-j] if k % 2 else -p[i-j]
            k += 1
        p.append(total)
    return p


def stats(args, p, e):
    n = args[0]
    if len(args) == 1 and n > 2:
        return p[n]+p[n-1], e[n]+e[n-1]+p[n-1]
    m = args[-1] if len(args) == 2 else 1
    r = n-m
    if m == r:
        u, v = comb(p[m]+1, 2), p[m]*e[m]
    else:
        u, v = p[m]*p[r], e[m]*p[r]+p[m]*e[r]
    return p[n]-1+u, e[n]-1+v+u


def check(tables, inputs, bad, p, e):
    flag = "--regular-diagram-jsonl" if tables else "--regular-count-jsonl"
    out = query(flag, inputs+bad+[inputs[0]])
    vertices, edges = 0, 0
    for args, row in zip(inputs, out):
        v, a = stats(args, p, e)
        if tables:
            actual = unpack(row.pop("adjacency"))
            expected = reference(args)
            assert actual == expected, (args, actual, expected)
            assert v == len(actual) and a == sum(map(len, actual.values())), args
            vertices += v
            edges += a
        assert label(row.pop("top")) == source(args), args
        assert row == dict(n=args[0], source="simple" if len(args) == 1 else "cyclic",
                           regularClasses=v, regularCovers=a), (args, row, v, a)
    for args in bad:
        err = next(out)
        assert "error" in err, (args, err)
    last = next(out)
    assert last["regularClasses"] == 2 and last["regularCovers"] == 1
    suffix = f", {vertices} vertices, {edges} arrows" if tables else ""
    print(f"{flag} passed for {len(inputs)} inputs{suffix}, {len(bad)} rejections and recovery.")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    small = [[n]+m for n in range(2, 15) for m in [[]]+[[i] for i in range(1, n)]]
    small += [[16], [16, 8]]
    big = [[n] for n in range(2, 151)]
    big += [[n, m] for n in range(2, 61) for m in range(1, n)]
    big += [[n, m] for n in (61, 80, 99, 100, 150, 200, 300)
            for m in (1, 3, n//2, n-1)]
    big += [[200], [300]]
    bad = [[], [0], [1], [0, 1], [1, 1], [2, 0], [4, 4], [8, 9], [3, 1, 2],
           [4, -1], ["5"], [2.5], [8, True], None]
    p = euler(max(t[0] for t in big))
    e = [sum(sum(p[i-j::-j]) for j in (2, 3) if j <= i) for i in range(len(p))]
    check(True, small, bad, p, e)
    check(False, big, bad, p, e)


if __name__ == "__main__":
    main()
