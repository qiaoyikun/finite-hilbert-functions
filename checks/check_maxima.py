"""Compare every maximizing Hilbert function against the actual Hasse lists.

Also exercise the compressed representation at lengths where expanding
the Hilbert functions would be impractical. Run after the Lean build.
"""
import json
from pathlib import Path
import subprocess

from check_table import finite_of_length
from hasse import diagram


def expand(pattern):
    return (tuple(pattern["start"]) + (2,)*pattern["twos"] + (1,)*pattern["ones"])


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    last = 160
    lengths = [*range(last+1), 3003, 10**6, 10**12, *(10**30 + j for j in range(4))]
    lean = Path(__file__).resolve().parents[1] / "lean"
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--maxima-json",
         *map(str, lengths)], cwd=lean, check=True, stdout=subprocess.PIPE, text=True,
        encoding="utf-8")
    lines = run.stdout.splitlines()
    assert len(lines) == len(lengths), (len(lines), len(lengths), lines[:1])
    disjoint, different, compared = [], [], 0
    for l, line in zip(lengths, lines):
        row = json.loads(line)
        assert row["length"] == l
        if l > last:
            a = (l+1)//4
            pattern = {"start": [1], "twos": a, "ones": l-1-2*a}
            for key, value in [("classes", a*(a+3)//2), ("covers", a*a+a-1)]:
                assert row[key] == {"maximum": value, "forms": [pattern]}, (l, row)
            continue
        sizes = {}
        for h in finite_of_length(l):
            _, adj = diagram(h)
            sizes[h] = len(adj), sum(map(len, adj.values()))
            compared += 1
        winners = []
        for i, key in enumerate(("classes", "covers")):
            expected = max((v[i] for v in sizes.values()), default=0)
            optimal = {h for h, v in sizes.items() if v[i] == expected}
            got = list(map(expand, row[key]["forms"]))
            assert row[key]["maximum"] == expected, (l, key, expected, row)
            assert len(got) == len(optimal) and set(got) == optimal, (l, key, got, optimal)
            winners.append(optimal)
        if winners[0] != winners[1]:
            different.append(l)
        if l and not winners[0] & winners[1]:
            disjoint.append(l)
            assert len(winners[0]) == len(winners[1]) == 1
            x, y = (sizes[next(iter(s))] for s in winners)
            assert x[0] - y[0] == 2 and y[1] - x[1] == (32 if l == 86 else 2)
    assert disjoint == [19, 21, 86] and different == disjoint + [88]
    print(f"Both maxima and all ties agree on {compared} diagrams through length {last}.")
    print("The sets differ at", different, "and have no common winner at", disjoint)
    print("Seven further compressed checks passed up to length 10^30+3.")


if __name__ == "__main__":
    main()
