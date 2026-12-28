"""Independent checks for quaternary pencils and their polar duals.

Use the arrows of Theorem 17 to reconstruct the orders, the separating
questions and the finite sample rows. Finite games are sanity checks.
The depth theorem for the complex orders is proved in Lean.
"""
from functools import lru_cache
from itertools import combinations

from check_quartic_samples import game
from check_tables import query

BASE = tuple(f"R{i}" for i in range(12)) + ("D",) + tuple(f"E{i}" for i in range(8))
MOVING = tuple(f"G({i})" for i in range(14))
LEVELS = dict(zip(BASE, (15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 10,
                        11, 11, 10, 9, 9, 8, 7, 6, 5)))
CHILDREN = dict(zip(BASE, (s.split() for s in (
    "R1 R2 R3", "R4 R5", "R4 R6", "R5 R6", "R7", "R7 R9", "R7 R8",
    "R10 D E0", "R10 E0", "R11", "R11 E1", "E2", "E1",
    "E1", "E2 E3", "E4", "E4 E5", "E6", "E7", "E7", ""))))
THIN = "R0 R1 R4 R7 D E1 E2 E4 E5 E6 E7".split()


def rank(x):
    return LEVELS.get(x, 15)


def edges(x):
    return CHILDREN.get(x, ["R1"])


@lru_cache(None)
def lower(x):
    return frozenset(edges(x)).union(*(lower(y) for y in edges(x)))


@lru_cache(None)
def pair(x, y):
    return x == y, y in edges(x), x in edges(y), y in lower(x), x in lower(y)


def questions():
    # A second moving vertex is needed to answer the question at level 15.
    vertices = BASE + MOVING[:2]
    answers = {x: {rank(y) for y in vertices if x != y and y not in lower(x)
                   and x not in lower(y)} for x in vertices}
    assert answers[MOVING[0]] == answers[MOVING[1]]
    tests = [{7, 9}, {10}, {11}, {12}, {13, 14, 15}]
    count = optimal = 0
    for k in range(12):
        for levels in combinations(range(5, 16), k):
            rows = {(rank(x), frozenset(answers[x].intersection(levels))) for x in vertices}
            assert (len(rows) == 22) == all(a.intersection(levels) for a in tests)
            if len(rows) == 22 and k == 5:
                optimal += 1
            count += 1
    assert count == 2048 and optimal == 6
    print(f"Checked all {count} lists without repetitions up to permutation, "
          f"including {optimal} optimal sets.")


def expected(n, named, closed):
    if named or n >= 2:
        return BASE + MOVING[:n if named else n-1]
    if not n:
        return ()
    if closed:
        return MOVING[:1] + tuple(y for y in BASE if y in lower(MOVING[0]))
    return tuple(THIN)


def check(closed):
    kind = "quaternary-pencil" + ("-lower" if closed else "") + "-test"
    cases = [(n, named) for n in range(13) for named in (False, True)]
    bad = [[], [-1, True], [1, 1], [1, "true"], [1.5, False], [2], [1, True, 3]]
    data = query("--"+kind+"-jsonl", cases+bad+[(2, False)])
    rows = games = 0
    for n, named in cases:
        panel = next(data)
        assert panel["kind"] == kind and panel["depth"] == n
        assert panel["parameters"] == (list(BASE) if named else [])
        labels = tuple(row["label"] for row in panel["vertices"])
        assert labels == expected(n, named, closed)
        assert len(labels) == len(set(labels)) == panel["minimum"]
        assert panel["lower"] == all(lower(x) <= set(labels) for x in labels)
        assert panel["lower"] == (closed or named or n != 1)
        extra = []
        for row in panel["vertices"]:
            x = row["label"]
            p = rank(x)
            rows += 1
            assert row["presentation"] == p
            assert row["output"] == {"law": 12+p, "derivations": 24-p}
            assert row["relation"] == {"law": 96+p, "derivations": 48-p}
            assert row["below"] == [y for y in BASE if y in lower(x)]
            assert row["targets"] == edges(x)
            assert row["inherited"] == [y for y in edges(x) if y in labels]
            retained = lower(x).intersection(labels)
            covers = retained.difference(*(lower(y) for y in retained))
            assert row["covers"] == [y for y in BASE if y in covers]
            extra.extend((x, y) for y in covers if y not in edges(x))
        assert extra == ([] if panel["lower"] else [("E1", "E5")])
        if n <= 3:
            large = BASE + MOVING[:n+2]
            assert game(labels, large, n, named, BASE, rank, pair)
            games += 1
            for i, x in enumerate(labels):
                if named and x in BASE:
                    continue
                trial = labels[:i] + labels[i+1:]
                works = n == 1 and not named and len({rank(y) for y in trial}) == 11
                assert game(trial, large, n, named, BASE, rank, pair) == works, (n, x)
                games += 1
    for _ in bad:
        assert "error" in next(data)
    assert next(data)["minimum"] == 22
    print(f"{kind} passed {len(cases)} samples, {rows} rows, {games} finite games "
          f"and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    questions()
    check(False)
    check(True)
