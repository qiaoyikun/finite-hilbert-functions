"""Independent check of all closed representatives through length twenty.

The Lean algorithm grows a shifted set by inserting one word at a time.
Here we generate the next layer by the least-divisor test and scan its
elements in descending lexicographic order with binary include/skip choices.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import subprocess

from check_table import admissible
from finite_type import family


@lru_cache(None)
def next_layers(n, previous, size):
    # A sorted word's lexicographically least immediate divisor omits
    # its last letter. Every other divisor is obtained by raising letters.
    pool = sorted((w + (j,) for w in previous
                   for j in range(w[-1] if w else 0, n)), reverse=True)
    need = {}
    for w in pool:
        # Only the adjacent raises of the last occurrence of an index
        # need checking. All further raises follow by transitivity.
        need[w] = [w[:j] + (x + 1,) + w[j+1:] for j, x in enumerate(w)
                   if x+1 < n and (j+1 == len(w) or x < w[j+1])]

    def visit(pos, chosen):
        if len(chosen) == size:
            yield tuple(sorted(chosen))
            return
        if len(chosen) + len(pool) - pos < size:
            return
        w = pool[pos]
        if all(x in chosen for x in need[w]):
            yield from visit(pos+1, chosen | {w})
        yield from visit(pos+1, chosen)

    return tuple(visit(0, frozenset()))


def representatives(h):
    try:
        finite = family(h)
    except ValueError:
        return []
    n = h[1] if len(h) > 1 else 0
    # Keep the last layer separately to allow reuse across different prefixes.
    partial = [(((),), ((),))]
    for size in h[1:]:
        partial = [(new, old+new) for prev, old in partial
                   for new in next_layers(n, prev, size)]
    result = sorted(tuple(sorted(words)) for _, words in partial)
    assert len(result) >= 1 and len(set(result)) == len(result), h
    if finite is not None or n <= 2:
        assert len(result) == 1, h
    return result


def check_one(h, data):
    expected = representatives(h)
    actual = [tuple(map(tuple, words)) for words in data["standardWords"]]
    assert actual == expected, (h, expected, actual)
    assert data["closed"] == len(actual), (h, data)
    for words in actual:
        by_degree = Counter(map(len, words))
        assert tuple(by_degree[i] for i in range(len(h))) == h, (h, words)
        assert len(set(words)) == len(words) == sum(h), h
        for w in words:
            for j, x in enumerate(w):
                rest = w[:j] + w[j+1:]
                assert rest in words, (h, w)
                for y in range(x+1, h[1]):
                    assert tuple(sorted(rest+(y,))) in words, (h, w, y)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    lean = Path(__file__).resolve().parents[1] / "lean"
    valid = list(admissible((1,), 19))
    invalid = [(), (0,), (2,), (1, 0), (1, 1, 2), (1, 3, 5, 8),
               (1, 2, 2, 3), (1, 3, 2, 0), (1, 2, 3, 1, 0, 1)]
    inputs = valid + invalid
    assert len(valid) == len(set(valid)) == 3933
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--closed-jsonl"],
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (len(lines), len(inputs), lines[:1])
    counts = Counter()
    for h, line in zip(inputs, lines):
        data = json.loads(line)
        check_one(h, data)
        counts[data["closed"]] += 1
    assert counts[0] == len(invalid)
    total = sum(k*v for k, v in counts.items())
    print(f"Lean and Python agree on {total} closed representatives of {len(valid)} "
          f"admissible functions through length 20, plus {len(invalid)} invalid inputs.")
    print("Closed orbit counts and their frequencies", sorted(counts.items()))


if __name__ == "__main__":
    main()
