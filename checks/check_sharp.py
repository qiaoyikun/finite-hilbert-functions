"""Generate extremal Hilbert functions, then test the inverse Lean count.

Enumerate each possible sequence of cutoffs *forward*. Compute layer sizes
by multiplying the monomial counts in the two blocks and summing, without
using the closed formulas in SharpLayers. No enumeration of orbits is needed.
"""
from collections import Counter
from itertools import accumulate
import json
from math import comb
from pathlib import Path
import subprocess


def words(n, j):
    return comb(n + j - 1, j)


def sizes(n, b, j):
    """Surviving counts at cutoffs 0,...,j, where the first block has b letters."""
    return tuple(accumulate(words(b, i) * words(n - b, j - i) for i in range(j + 1)))


def profiles(n, depth, *, terminal_only=False):
    # Both partitions of the alphabet coincide for n=2.
    for b in sorted({1, n - 1}):
        full = (1, n)
        tails = []
        for j in range(2, depth + 1):
            layer = sizes(n, b, j)
            assert layer[-1] == words(n, j)
            new = [(full + (size,), c) for c, size in enumerate(layer[:-1])]
            if not terminal_only:
                for h, cap in tails:
                    new.extend((h + (size,), c) for c, size in enumerate(layer[:cap]))
            tails = new
            full += (layer[-1],)
            yield from (h for h, _ in tails)


def cases():
    expected = Counter()
    for n in range(2, 9):
        expected.update(profiles(n, 10))
    assert expected[(1, 3, 6, 10, 15, 21, 28, 36, 45, 45, 21)] == 2
    for n in (10**6, 10**12, 10**30):
        expected.update(profiles(n, 8, terminal_only=True))
    expected.update(h for h in profiles(3, 40, terminal_only=True) if len(h) > 11)
    # In the terminal-only ranges modifying the top layer still leaves
    # a full prefix. In the other ranges all profiles have been generated.
    for h in list(expected):
        for delta in (-1, 1):
            expected.setdefault(h[:-1] + (h[-1] + delta,), 0)
    for n in range(2, 9):
        for j in range(1, 11):
            h = tuple(words(n, i) for i in range(j + 1))
            assert not expected[h]
            expected[h] = 0
    for j in range(1, 42):
        expected[(1,)*j] = 1
    for h in [(), (0,), (2,), (1, 0), (1, 1, 2), (1, 2, 2, 3), (1, 4, 10, 10, 0)]:
        assert not expected[h]
        expected[h] = 0
    assert set(expected.values()) == {0, 1, 2}
    return expected


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    expected = cases()
    lean = Path(__file__).resolve().parents[1] / "lean"
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--sharp-count-jsonl"],
        input="".join(json.dumps(h) + "\n" for h in expected),
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8")
    lines = proc.stdout.splitlines()
    assert len(lines) == len(expected), (len(lines), len(expected), lines[:1])
    for (h, count), line in zip(expected.items(), lines):
        assert int(line) == count, (h, count, line)
    print(f"All {len(lines)} sharp counts agree.", sorted(Counter(expected.values()).items()))


if __name__ == "__main__":
    main()
