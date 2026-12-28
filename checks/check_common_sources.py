"""Check common source families by listing all root partitions.

For each partition, derive its outgoing labels directly and record
the family for every subset of those labels. No degree optimization
or sharp support formula from the Lean calculator is used here.
"""

from collections import Counter
from itertools import combinations

from check_binary import partitions
from check_tables import query


def subsets(labels):
    for size in range(len(labels) + 1):
        yield from combinations(labels, size)


def expected(bound, tail, strict=False):
    counts, dimensions = Counter(), {}
    minimum = 2 if tail else 3
    for r in (range(2, bound + 1) if tail else [bound]):
        for parts in partitions(r, r):
            if len(parts) < minimum:
                continue
            if tail:
                labels = {r, *parts}
            else:
                labels = {min(a, r-a) for a in parts}
            choices = [tuple(sorted(labels))] if strict else subsets(sorted(labels))
            for js in choices:
                counts[js] += 1
                dimensions[js] = max(dimensions.get(js, 0), len(parts) - minimum)
    last = bound if tail else bound // 2
    for js in subsets(range(1, last + 1)):
        if js not in counts:
            result = dict(kind="empty", classes=0, dimension=None)
        elif dimensions[js] == 0:
            result = dict(kind="finite", classes=counts[js], dimension=0)
        else:
            result = dict(kind="continuum", classes=None, dimension=dimensions[js])
        yield [bound, *js], result


def compare(tail, strict=False):
    flag = ("--tail" if tail else "--binary") + ("-exact" if strict else "-sources") + "-jsonl"
    bounds = range(15) if tail else range(2, 21 if strict else 29)
    cases = [c for n in bounds for c in expected(n, tail, strict)]
    # Repetitions, reversed order, invalid entries, and recovery in the same stream.
    invalid = [[], [-1], [4, -1], [4, 0], [4, 5], [4, "1"], {"n": 4}]
    if not tail:
        invalid += [[0], [1], [4, 3]]
    cases.extend((a, None) for a in invalid)
    shapes = {tuple(a[1:]): b for a, b in expected(6, tail, strict)}
    cases += [([6, 3, 2, 2, 3], shapes[2, 3]), ([6], shapes[()])]
    if strict:
        for n in (7, 9, 12, 13):
            for args, ans in expected(n, tail, True):
                if ans['kind'] != 'empty':
                    cases.append(([n, *reversed(args[1:]), args[1]], ans))
    tally = Counter()
    for (args, ans), got in zip(cases, query(flag, [a for a, _ in cases])):
        if ans is None:
            assert set(got) == {"error"} and got["error"], (flag, args, got)
            tally["invalid"] += 1
        else:
            assert got == ans, (flag, args, ans, got)
            tally[got["kind"]] += 1
            if got["kind"] == "finite":
                assert 1 <= got["classes"] <= (2 if tail and not strict else 1), (args, got)
    print(flag, len(cases), dict(sorted(tally.items())))


if __name__ == "__main__":
    for is_tail in (False, True):
        compare(is_tail)
        compare(is_tail, strict=True)
