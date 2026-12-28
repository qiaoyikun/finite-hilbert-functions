"""Compare the closed-orbit calculator with full rational Leibniz matrices.

The monomial criterion in Lean counts individual forbidden replacements.
This check constructs each radical multiplication table, writes the linear
equations for all d^2 entries of a derivation, and solves them over Q.
Run after building the Lean project.
"""
from collections import Counter
from pathlib import Path
from itertools import product
import json
import subprocess

from check_closed import representatives
from check_table import admissible
from check_tangent import echelon, leibniz


def matrix_dimensions(h, words):
    assert words[0] == ()
    index = {w: i for i, w in enumerate(words[1:])}
    d = len(index)
    basis = range(d)
    mul = {}
    for u, v in product(index, repeat=2):
        w = tuple(sorted(u + v))
        mul[index[u], index[v]] = {index[w]: 1} if w in index else {}
    law = len(echelon(leibniz(basis, mul)))
    derivations = d*d - law
    presentation = (h[1] if d else 0)*d - derivations
    return presentation, law, derivations


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    lean = Path(__file__).resolve().parents[1] / "lean"
    good = sorted(admissible((1,), 19), key=lambda h: (sum(h), h))
    invalid = [(), (0,), (2,), (1, 0), (1, 1, 2), (1, 3, 5, 8),
               (1, 2, 2, 3), (1, 3, 2, 0), (1, 2, 3, 1, 0, 1)]
    assert len(good) == 3933
    inputs = invalid + good
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--closed-dimensions-jsonl"],
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (len(lines), len(inputs), lines[:1])
    print(f"Read {len(lines)} responses. Checking against rational ranks.", flush=True)
    query = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--sharp-count-jsonl"],
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    counts = [int(x) for x in query.stdout.splitlines()]
    assert len(counts) == len(inputs)
    hist = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--closed-profile-jsonl"],
        cwd=lean, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    profiles = [json.loads(x) for x in hist.stdout.splitlines()]
    assert len(profiles) == len(inputs)
    totals = Counter()
    varying = 0
    sharp = Counter()
    for h, line, count, profile in zip(inputs, lines, counts, profiles):
        expected = representatives(h)
        data = json.loads(line)
        assert [tuple(map(tuple, e["standardWords"])) for e in data] == expected, h
        varying += int(len({e["presentation"] for e in data}) > 1)
        distribution = Counter()
        found = 0
        for words, e in zip(expected, data):
            actual = tuple(e[k] for k in ("presentation", "law", "derivations"))
            computed = matrix_dimensions(h, words)
            assert actual == computed, (h, words, actual, computed)
            totals[sum(h)] += 1
            distribution[computed[0]] += 1
            found += int(computed[0] == (max(0, h[1]-1) if len(h) > 1 else 0))
        assert list(map(tuple, profile)) == sorted(distribution.items()), (h, profile, distribution)
        assert count == found <= 2, (h, count, found)
        if expected:
            sharp[found] += 1
    assert sum(totals.values()) == 9755, totals
    print(f"All {sum(totals.values())} triples agree for {len(good)} admissible functions "
          f"through length 20. All {len(invalid)} invalid inputs give empty lists.")
    print(f"All {len(profiles)} closed profiles agree with the rational ranks.")
    print(f"Functions having closed classes of different dimensions: {varying}.")
    print("Classes attaining the sharp bound per admissible function", sorted(sharp.items()))
    print("Representatives by length", sorted(totals.items()))


if __name__ == "__main__":
    main()
