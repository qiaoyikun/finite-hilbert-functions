"""Check optimal plane cubic and cubic pencil samples on finite comparison diagrams.

Both directions of the games use the ambient order, covers, and dimension
predicates. The theorems for the infinite structures are in Lean.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

import check_cubic_pencil as pencil
import check_plane_cubic as plane
from check_quartic_samples import game
from check_tables import query

SIGNS = ("P", "T", "D+", "D-", "R(1)", "R(-1)")
EIGHT = tuple(plane.SINGULAR)


def signed(label):
    if label == "P":
        return 1, []
    if label in ("T", "D+", "D-"):
        return 2, ["P"]
    return 3, ["T"] + {"R(1)": ["D+"], "R(-1)": ["D-"]}.get(label, [])


def cubic(label):
    if label in plane.SINGULAR:
        _, p, _, targets = plane.SINGULAR[label]
        return p, targets
    return 8, ["C"]


def verify_row(row, is_plane):
    label = row["label"]
    if is_plane:
        model = (plane.SINGULAR[label] if label in plane.SINGULAR else
                 plane.smooth_model(Q(label[2:-1])))[0]
        c = list(map(Q, row["model"]))
        assert c == model
        plane.verify_tables(c, row)
        p = plane.affine_rank(c)-1
        assert row["relation"] == {"law": 270+p, "derivations": 54-p}
        assert row["output"] == {"law": 70+p, "derivations": 30-p}
    else:
        assert label == row["table"]["label"]
        p = pencil.check_table(row["table"])
        assert (row["law"], row["derivations"]) == (35+p, 14-p)
    assert row["presentation"] == p


def check(is_plane):
    if is_plane:
        kind, base, stats = "plane-cubic", EIGHT, cubic
        start = ("P", "D", "L", "G", "C", "W(0)")
        extra = tuple(f"W({i})" for i in range(13))
    else:
        kind, base, stats = "cubic-pencil", SIGNS, signed
        start = ("P", "T", "R(infinity)")
        extra = tuple(f"R({i+2})" for i in range(13))

    @lru_cache(None)
    def lower(x):
        return frozenset(stats(x)[1]).union(*(lower(y) for y in stats(x)[1]))

    @lru_cache(None)
    def pair(x, y):
        return (x == y, y in stats(x)[1], x in stats(y)[1], y in lower(x), x in lower(y))

    def play(s, big, m, named):
        return game(s, big, m, named, base, lambda x: stats(x)[0], pair)

    cases = [(m, named) for m in range(13) for named in (False, True)]
    bad = [[], [-1, True], [1, 1], [1, "true"], [1.5, False], [2], [1, True, 3]]
    out = query("--"+kind+"-test-jsonl", cases+bad+[(2, False)])
    seen = {}
    games = rows = 0
    for (m, named), data in zip(cases, out):
        assert data["kind"] == kind+"-test" and data["depth"] == m
        assert data["parameters"] == (list(base) if named else [])
        if named:
            expected = base + extra[:m]
        elif m < 2:
            expected = start if m else ()
        elif m == 2 and not is_plane:
            expected = base
        else:
            expected = base + extra[:m-1]
        labels = tuple(v["label"] for v in data["vertices"])
        assert labels == expected and len(set(labels)) == data["minimum"]
        for v in data["vertices"]:
            rows += 1
            x = v["label"]
            assert (v["presentation"], v["targets"]) == stats(x) and lower(x) <= set(labels)
            if x not in seen:
                verify_row(v, is_plane)
                seen[x] = v
            assert seen[x] == v
        if m <= 4:
            big = base + extra[:m+1]
            if not is_plane:
                big += ("R(infinity)",)
            assert play(labels, big, m, named)
            games += 1
            # Test every subset through depth three, without a closure assumption.
            if m <= 3:
                for k in range(len(big)+1):
                    for trial in combinations(big, k):
                        if named and not set(base) <= set(trial):
                            continue
                        if named or m >= 2:
                            works = set(base) <= set(trial) and k >= len(expected)
                        else:
                            works = not m or len({stats(x)[0] for x in trial}) == len(start)
                        assert play(trial, big, m, named) == works, (trial, m, named)
                        games += 1
    for _ in bad:
        assert "error" in next(out)
    assert next(out)["minimum"] == (9 if is_plane else 6)
    print(f"{kind} passed {len(cases)} samples, {rows} rows, {len(seen)} distinct classes, "
          f"{games} finite games and {len(bad)} malformed inputs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check(False)
    check(True)
