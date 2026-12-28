"""Compare unlabelled finite Hasse orders and count them at fixed length.

An equality of signatures is checked by exhibiting an edge-preserving
bijection. Different signatures cannot arise from isomorphic orders.
"""
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
import subprocess

from check_lean import LEAN
from check_table import finite_of_length
from check_tables import query
from hasse import diagram


def signature(graph):
    @lru_cache(None)
    def paths(x):
        return sum(paths(y) for y in graph[x]) if graph[x] else 1

    tops = set(graph).difference(*graph.values())
    return len(graph), sum(map(len, graph.values())), sum(map(paths, tops))


def check_bijection(left, right):
    assert len(left) == len(right)
    if left == right:
        return

    def works(images):
        f = dict(zip(left, images))
        return all(set(map(f.get, vs)) == set(right[f[x]]) for x, vs in left.items())

    if works(right):
        return
    # For chains the number of descendants fixes the only possible relabelling.
    def chain(graph):
        roots = set(graph).difference(*graph.values())
        if len(roots) != 1 or max(map(len, graph.values())) > 1:
            return []
        result = []
        todo = list(roots)
        while todo:
            x = todo.pop()
            result.append(x)
            todo.extend(graph[x])
        return result

    a, b = chain(left), chain(right)
    if len(a) == len(b) == len(left):
        assert works(map(dict(zip(a, b)).get, left))
        return
    assert len(left) <= 5, (left, right)
    assert any(works(p) for p in permutations(right)), (left, right)


def comparisons(last):
    seen = {}
    counts = {}
    pairs = defaultdict(set)
    tests = []
    total = 0
    for length in range(1, last+1):
        here = {}
        for h in sorted(finite_of_length(length)):
            total += 1
            graph = diagram(h)[1]
            key = signature(graph)
            pairs[key[:2]].add(key[2])
            assert here.setdefault(key[:2], key) == key
            k, rep = seen.setdefault(key, (h, graph))
            check_bijection(graph, rep)
            tests.append(([h, k], True))
        counts[length] = len(here)
    assert {k: v for k, v in pairs.items() if len(v) > 1} == {(9, 11): {4, 5}}
    # Include all pairs of distinct representatives, even across lengths.
    reps = [h for h, _ in seen.values()]
    tests.extend(([h, k], False) for i, h in enumerate(reps) for k in reps[:i])
    for bad in ([], [0], [1, 0], [1, 2, 4], [1, 3, 3], [1, 4, 2]):
        tests.extend([(([1], bad), None), ((bad, [1]), None)])
    big = 10**30
    tests.append(([[1, big, 1], [1, big, big*(big+1)//2-1]], True))
    print(f"Checked {total} diagrams at lengths 1..{last} in {len(seen)} groups.")
    answers = query("--same-order-jsonl", [x for x, _ in tests])
    for (x, want), got in zip(tests, answers):
        assert got is want, (x, want, got)
    print("Comparisons", Counter(want for _, want in tests))
    return counts


def check_counts(counts):
    counts[0] = 0
    for l in (10**6, 10**12, 10**30+3):
        q, r = divmod(l-16, 12)
        counts[l] = counts[16+r]+15*q
    out = subprocess.run(["lake", "env", "lean", "--run", "Checks/Hasse.lean",
                          "--order-count", *map(str, counts)], cwd=LEAN,
                         capture_output=True, text=True, check=True)
    rows = list(csv.reader(out.stdout.splitlines()))
    assert rows[0] == ["length", "orders"]
    assert [(int(l), int(d)) for l, d in rows[1:]] == list(counts.items())
    print("Order counts agree through length 120 and on three large lengths.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_counts(comparisons(120))
