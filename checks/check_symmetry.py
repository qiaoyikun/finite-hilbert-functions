"""Enumerate graph automorphisms independently of the Lean order proofs.

Refine the partition by sizes of intervals and the colours on adjacent
vertices. Every remaining permutation is tested against all directed
edges. Compare the entire group to the printed transpositions.
"""
import csv
import subprocess
from math import comb, isqrt
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product

from check_lean import LEAN
from check_orders import signature
from check_table import finite_of_length
from check_tables import query
from hasse import diagram, dimensions


def automorphisms(graph):
    ids = {v: 1 << i for i, v in enumerate(graph)}
    up = {v: [] for v in graph}
    for v in graph:
        for w in graph[v]:
            up[w].append(v)

    def sizes(adj):
        @lru_cache(None)
        def closure(v):
            mask = ids[v]
            for w in adj[v]:
                mask |= closure(w)
            return mask

        out = {v: bin(closure(v)).count("1") for v in graph}
        closure.cache_clear()
        return out

    below, above = sizes(graph), sizes(up)
    cols = {v: (below[v], above[v]) for v in graph}
    while True:
        groups = defaultdict(list)
        for v in graph:
            groups[(cols[v], tuple(sorted(cols[w] for w in graph[v])),
                    tuple(sorted(cols[w] for w in up[v])))].append(v)
        if len(groups) == len(set(cols.values())):
            break
        cols = {v: i for i, vs in enumerate(groups.values()) for v in vs}
    blocks = [vs for vs in groups.values() if len(vs) > 1]
    support = [v for vs in blocks for v in vs]
    answers = set()
    for choices in product(*(permutations(vs) for vs in blocks)):
        mapping = {v: v for v in graph}
        mapping.update(zip(support, (w for order in choices for w in order)))
        if all(mapping[w] in graph[mapping[v]] for v in graph for w in graph[v]):
            answers.add(tuple(mapping[v] for v in graph))
    return answers


def generated(graph, answer):
    fixed = set()
    group = {tuple(graph)}
    for swaps in answer["generators"]:
        assert swaps
        perm = {v: v for v in graph}
        for x, y in swaps:
            assert x != y and x in graph and y in graph and not {x, y} & fixed
            perm[x], perm[y] = y, x
            fixed.update([x, y])
        group |= {tuple(perm[v] for v in p) for p in group}
    assert len(group) == answer["orderAutomorphisms"] == 2**len(answer["generators"])
    return group


def large_counts(l):
    # Reconstruct the fibre histogram from the number of ambiguous
    # orders. Exactly one of these orders may occur more than twice.
    orders = l+(l+1)//4+(l%2 == 0)+(l%6 in (2, 4))
    double = 2+l%2+(isqrt(8*l+9)**2 == 8*l+9)
    m = 2
    k = 2
    while comb(2*k, k) <= l:
        a, b = 2*k, 2*k
        while comb(b, k) < l:
            b *= 2
        while a < b:
            j = (a+b)//2
            if comb(j, k) < l:
                a = j+1
            else:
                b = j
        if comb(a, k) == l:
            m += 1 if a == 2*k else 2
        k += 1
    unique = orders-double-1
    functions = m+2*double+unique
    pairs = m*m+4*double+unique
    return (functions, orders, functions-4, 3, 1, orders+9, functions+10, pairs, pairs+12)


def check_totals(last, seen, fibres):
    expected = {}
    for l in range(last+1):
        sizes = fibres[l]
        groups = {key: seen[key][1] for key in sizes}
        hist = Counter()
        for key, m in sizes.items():
            hist[groups[key]] += m
        expected[l] = (sum(sizes.values()), len(sizes), hist[1], hist[2], hist[8],
                       sum(groups.values()), sum(groups[k]*m for k, m in sizes.items()),
                       sum(m*m for m in sizes.values()), sum(groups[k]*m*m for k, m in sizes.items()))
    for l in (3003, 10**12, 10**30, 10**30+1, comb(10**8, 6), comb(100, 50)):
        expected[l] = large_counts(l)
    proc = subprocess.run(["lake", "env", "lean", "--run", "Checks/Hasse.lean",
                           "--symmetry-count", *map(str, expected)], cwd=LEAN,
                          capture_output=True, text=True, check=True)
    rows = list(csv.reader(proc.stdout.splitlines()))
    assert rows[0] == ["length", "functions", "orders", "rigid", "two", "eight",
                       "onOrders", "onFunctions", "matchedPairs", "isomorphisms"]
    assert len(rows) == len(expected)+1
    for row, (l, ns) in zip(rows[1:], expected.items()):
        assert tuple(map(int, row)) == (l, *ns), (row, l, ns)
    print(f"Symmetry totals match through length {last} and on six large lengths.")


def check(last=120):
    hs = [h for l in range(1, last + 1) for h in sorted(finite_of_length(l))]
    invalid = [[], [1,0], [1,2,4], [1,4,2]]
    rows = list(query("--symmetries-jsonl", hs + invalid))
    assert rows[len(hs):] == [None]*len(invalid)
    totals = Counter()
    seen = {}
    fibres = defaultdict(Counter)
    pairs = []
    expected = []
    for h, answer in zip(hs, rows):
        name, graph = diagram(h)
        actual = automorphisms(graph)
        assert generated(graph, answer) == actual, (h, answer)
        dims = dimensions(h, name, graph)
        for p in actual:
            assert all(dims[x] == dims[y] for x, y in zip(graph, p)), h
        totals[len(actual)] += 1
        key = signature(graph)
        fibres[sum(h)][key] += 1
        rep, count = seen.setdefault(key, (h, len(actual)))
        assert count == len(actual)
        for k in (h, rep) if h != rep else (h,):
            pairs.append([h,k])
            expected.append(dict(order=count, withDimensions=count if h == k else 0))
    for j, (left, _) in enumerate(seen.values()):
        for right, _ in list(seen.values())[:j]:
            pairs.append([left, right])
            expected.append(dict(order=0, withDimensions=0))
    for h in invalid:
        pairs.extend([[h, [1]], [[1], h]])
        expected.extend([None, None])
    for p, a, b in zip(pairs, query("--isomorphisms-jsonl", pairs), expected):
        assert a == b, (p, a, b)
    check_totals(last, seen, fibres)
    print(f"{len(hs):,} finite orders through length {last}, group sizes {dict(totals)}, "
          f"{len(pairs):,} pairs checked with and without dimension labels")


if __name__ == "__main__":
    check()
