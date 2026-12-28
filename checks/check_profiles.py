"""Independently count closed quadratic dimensions by triangular diagrams.

The Lean recurrence keeps multiplicities of weight, dimension and run data.
Here a strict partition gives the column heights of a shifted symmetric
diagram. We construct the rows and compare their actual sets of partners.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import subprocess


def dimension(n, heights):
    # In reverse variable order a column of height k starts at its diagonal.
    # Unused variables have empty rows, even when n is very large.
    used = heights[0] if heights else 0
    rows = [0]*used
    for i, k in enumerate(heights):
        assert i+k <= used <= n
        rows[i] |= ((1 << k)-1) << i
        for j in range(i, i+k):
            rows[j] |= 1 << i
    same = Counter(rows)
    same[0] += n-used
    return (n*n - sum(c*c for c in same.values()))//2


def partitions(n, q):
    if q == 0:
        yield ()
    for k in range(min(n, q), 0, -1):
        if k*(k+1)//2 < q:
            break
        for t in partitions(k-1, q-k):
            yield (k,) + t


def one(n, q):
    return Counter(dimension(n, h) for h in partitions(n, q))


def cases():
    data = {}
    for n in range(1, 14):
        N = n*(n+1)//2
        by_size = defaultdict(Counter)
        for k in range(n+1):
            for h in combinations(range(n, 0, -1), k):
                p = dimension(n, h)
                by_size[sum(h)][p] += 1
        assert len(by_size) == N+1
        assert sum(sum(a.values()) for a in by_size.values()) == 2**n
        data[1, n] = by_size[0]
        for q in range(1, N+1):
            assert by_size[q] == by_size[N-q]
            if n >= 2:
                assert by_size[q][N-n] == int(q in (n*n//4, (n+1)**2//4))
            data[1, n, q] = by_size[q]
        for q in (0, N+1, N+2):
            data[1, n, q] = {}
    for n in (16, 20, 24):
        q = n*(n+1)//4
        data[1, n, q] = one(n, q)
    for n in (10**6, 10**12, 10**30):
        N = n*(n+1)//2
        for q in (1, 2, 5, 10, 17, 24):
            data[1, n, q] = data[1, n, N-q] = one(n, q)
        data[1, n, N] = {0: 1}
        data[1, n, N+1] = {}
        data[1, n, 1, 1] = {2*(n-1): 1}
    for h in ((), (1, 0, 2), (1, 0, 0), (0, 1, 1), (2, 3, 3), (1, 3, 2, 1, 0)):
        data[h] = {}
    return data


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    data = cases()
    print(f"Checking {len(data)} inputs.", flush=True)
    lean = Path(__file__).resolve().parents[1] / "lean"
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--closed-profile-jsonl"],
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in data))
    lines = run.stdout.splitlines()
    assert len(lines) == len(data), (len(lines), len(data), lines[:1])
    for h, line in zip(data, lines):
        actual = list(map(tuple, json.loads(line)))
        expected = sorted(data[h].items())
        assert actual == expected, (h, actual, expected)
    print(f"All {len(lines)} profiles agree, including both ends in 10^30 variables.")
    for n in (16, 20, 24):
        result = data[1, n, n*(n+1)//4]
        print(f"Central layer, n={n}: {sum(result.values())} classes, {len(result)} dimensions.")


if __name__ == "__main__":
    main()
