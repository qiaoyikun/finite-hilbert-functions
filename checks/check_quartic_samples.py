"""Independent quartic sample checks.

Recover both quartics from the integral tables. Compare bounded-depth
first-order theories by a finite back-and-forth game. The large comparison
diagram is finite. The proof for the complex diagram is in QuarticNamed.
"""
from functools import lru_cache
from itertools import combinations

from check_quartic import H, K, check_table, check_relation_table
from check_tables import query

DIAMOND = ("P", "T", "D", "R(-27/64)")


def targets(x):
    if x == "P":
        return []
    if x in ("T", "D"):
        return ["P"]
    return ["T", "D"] if x == DIAMOND[-1] else ["T"]


def level(x):
    return 0 if x == "P" else 1 if x in ("T", "D") else 2


def pair(x, y):
    """Equality, cover and strict order in both directions."""
    return (x == y, y in targets(x), x in targets(y),
            x != y and (y == "P" or y in targets(x)),
            x != y and (x == "P" or x in targets(y)))


def game(small, large, depth, named, base=DIAMOND, rank=level, relation=pair):
    """Use actual partial bijections, with no vertex-type reduction."""
    constants = base if named else ()
    assert set(constants) <= set(small) & set(large)

    @lru_cache(None)
    def play(xs, ys, left):
        if not left:
            return True
        # Rechoosing an already matched point gains no information.
        small_new = [x for x in small if x not in xs]
        large_new = [y for y in large if y not in ys]

        def reply(x, y):
            return (rank(x) == rank(y)
                    and all(relation(x, a) == relation(y, b) for a, b in zip(xs, ys))
                    and play(xs+(x,), ys+(y,), left-1))

        return (all(any(reply(x, y) for y in large_new) for x in small_new)
                and all(any(reply(x, y) for x in small_new) for y in large_new))

    return play(constants, constants, depth)


def check(kind, h, inverse):
    cases = [(n, named) for n in range(13) for named in (False, True)]
    bad = [[], [-1, True], [1, 1], [1, "true"], [1.5, False], [2], [1, True, 3]]
    out = query("--"+kind+"-test-jsonl", cases+bad+[(2, False)])
    tables = {}
    games = rows = 0
    for (n, named), data in zip(cases, out):
        assert data["kind"] == kind+"-test" and data["depth"] == n
        assert data["parameters"] == (list(DIAMOND) if named else [])
        expected = n+4 if named else (0, 3)[n] if n < 2 else n+3
        sample = tuple(v["label"] for v in data["vertices"])
        assert len(set(sample)) == len(sample) == data["minimum"] == expected
        if named or n >= 2:
            assert sample == DIAMOND + tuple(f"R({i})" for i in range(expected-4))
        for v in data["vertices"]:
            rows += 1
            label, table = v["label"], v["table"]
            assert table["label"] == label
            if label not in tables:
                tables[label] = (table, inverse(table))
            prior, p = tables[label]
            assert prior == table and p == level(label)+1
            d = sum(h)-1
            assert (v["presentation"], v["law"], v["derivations"]) == (p, (d-2)*d+p, 2*d-p)
            assert v["targets"] == targets(label) and set(v["targets"]) <= set(sample)
        if n <= 4:
            big = DIAMOND + tuple(f"R({i})" for i in range(n+1))
            assert game(sample, big, n, named)
            games += 1
            # Check every smaller subset, even if it is not downward closed.
            for size in range(expected):
                for trial in combinations(big, size):
                    if named and not set(DIAMOND) <= set(trial):
                        continue
                    assert not game(trial, big, n, named), (trial, n, named)
                    games += 1
    for _ in bad:
        assert "error" in next(out)
    assert next(out)["minimum"] == 5
    print(f"{kind} passed {len(cases)} samples, {rows} rows, {len(tables)} distinct tables, "
          f"{games} finite games and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check("quartic", H, check_table)
    check("quartic-relation", K, check_relation_table)
