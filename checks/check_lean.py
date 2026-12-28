"""Compare the Python calculator and the rendered Lean result, edge by edge.

Run after (cd lean && lake build) with Python 3.9 or newer. This tests the
agreement with Lean's certified string labels and with the six totals by
length. Python parsing and the CLI are separate from the Lean proofs.
"""
from collections import Counter, defaultdict
from functools import lru_cache
import csv
import json
from pathlib import Path
from runpy import run_path
import subprocess

from check_table import admissible, finite_of_length
from hasse import diagram

LEAN = Path(__file__).resolve().parents[1] / "lean"


def sample():
    finite = [h for n in range(1, 81) for h in finite_of_length(n)]
    small = set(admissible((1,), 19))
    infinite = sorted(small.difference(finite))
    bad = [(), (0,), (2,), (1, 0), (1, 1, 2), (1, 3, 5, 8),
           (1, 2, 2, 3), (1, 3, 2, 0), (1, 2, 3, 1, 0, 1)]
    assert len(finite) == len(set(finite)) == 4380
    assert len(small) == 3933 and len(infinite) == 3618
    return finite + infinite + bad


def compare(h, data, totals, lengths):
    try:
        row, adj = diagram(h)
    except ValueError:
        assert data == {"kind": "empty"}, (h, data)
        totals["empty"] += 1
        return
    if row is None:
        assert data == {"kind": "continuum"}, (h, data)
        totals["continuum"] += 1
        return
    assert data["kind"] == "finite" and data["row"] == row, (h, data)
    vertices = data["adjacency"]
    assert len(vertices) == data["classes"] == len(adj), h
    assert {v for v, _ in vertices} == set(adj), (h, vertices, adj)
    for v, children in vertices:
        assert sorted(children) == sorted(adj[v]), (h, v, children, adj[v])
    assert data["covers"] == sum(map(len, adj.values())), h
    maxima = set(adj) - {w for targets in adj.values() for w in targets}
    assert data["components"] == len(maxima), h

    # Compute every vertex's path lengths to the minimum from the edges alone.
    @lru_cache(maxsize=None)
    def depths(v):
        if not adj[v]:
            return {0}
        return {n + 1 for w in adj[v] for n in depths(w)}

    spectrum = sorted({d for v in maxima for d in depths(v)})
    assert data["chainLengths"] == spectrum, (h, data["chainLengths"], spectrum)
    assert data["ranked"] == all(len(depths(v)) == 1 for v in adj), h
    totals["unranked"] += int(not data["ranked"])
    totals["unequal_lengths"] += int(len(spectrum) > 1)
    depths.cache_clear()
    totals["finite"] += 1
    totals["vertices"] += len(adj)
    totals["arrows"] += data["covers"]
    lengths[sum(h)].update(finite=1, classes=len(adj), covers=data["covers"],
                           components=len(maxima))


def compare_lengths(lengths):
    # The same pinned repository that supplies the Lean dependency.
    reference = run_path(str(LEAN / ".lake" / "packages" / "HilbertModality"
                             / "computations" / "lengths.py"))["counts"]
    query = [*range(1025), 3003, 10**6, 10**12]
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--length",
         *map(str, query)], cwd=LEAN, check=True, stdout=subprocess.PIPE,
        text=True, encoding="utf-8")
    rows = list(csv.DictReader(run.stdout.splitlines()))
    assert len(rows) == len(query), rows[:2]
    for n, row in zip(query, rows):
        data = {key: int(value) for key, value in row.items()}
        assert data["length"] == n
        counts = reference(n) if n else (0, 0, 0)
        assert (data["finite"], data["one"], data["atMostOne"]) == counts, (row, counts)
        assert data["components"] == data["finite"] + (n >= 7), row
        if n <= 80:
            for key in ("finite", "classes", "covers", "components"):
                assert data[key] == lengths[n][key], (n, key, data, lengths[n])
    print("Aggregated all individual diagrams for every length through 80.")
    print("Compared modality counts at lengths 1..1024, 3003, 10^6 and 10^12.")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    inputs = sample()
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--jsonl"],
        cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (len(lines), len(inputs), lines[:1])
    totals = Counter()
    lengths = defaultdict(Counter)
    for h, line in zip(inputs, lines):
        compare(h, json.loads(line), totals, lengths)
    assert totals["finite"] == 4380 and totals["continuum"] == 3618
    assert totals["unranked"] == 2 and totals["unequal_lengths"] == 76
    print(f"Lean and Python agree on {totals['finite']} finite diagrams through length 80.")
    print(f"Compared {totals['vertices']} vertex labels and {totals['arrows']} arrows.")
    print("Verified all chain lengths and ranks. There are 2 unranked diagrams and "
          "76 with more than one maximal chain length.")
    print(f"Checked {totals['continuum']} infinite cases and {totals['empty']} invalid inputs.")
    compare_lengths(lengths)


if __name__ == "__main__":
    main()
