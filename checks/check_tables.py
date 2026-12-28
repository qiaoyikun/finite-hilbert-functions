"""Read the exported integer tables, independently of the Lean decoder.

For every finite diagram through length 20 check associativity, the radical
filtration, and the full rational system of Leibniz equations at every label.
Check every closed table against multiplication of standard monomials for
all Hilbert functions through length 20, including the positive-modality cases.
"""
from collections import Counter
from itertools import combinations_with_replacement
import json
import subprocess

from check_closed import representatives
from check_lean import LEAN, sample
from check_tangent import orbit_dimension
from hasse import diagram, dimensions


def query(flag, inputs):
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", flag],
        cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (flag, len(lines), lines[:1])
    return map(json.loads, lines)


def unpack(h, record):
    d = record["rank"]
    assert type(d) is int and d == sum(h)-1
    basis = range(d)
    mul = {(i, j): {} for i in basis for j in basis}
    for i, j, k, c in record["entries"]:
        assert all(type(t) is int for t in (i, j, k, c))
        assert 0 <= i <= j < d and k in basis and c != 0
        assert k not in mul[i, j], (h, i, j, k, c)
        mul[i, j][k] = mul[j, i][k] = c
    return basis, mul


def check_finite(h, data, counts):
    try:
        row, adj = diagram(h)
    except ValueError:
        assert data == {"kind": "empty"}, (h, data)
        counts["empty"] += 1
        return
    if row is None:
        assert data == {"kind": "continuum"}, (h, data)
        counts["continuum"] += 1
        return
    assert data["kind"] == "finite"
    ts = data["vertices"]
    assert len(ts) == len(adj) and {t["label"] for t in ts} == set(adj)
    expected = dimensions(h, row, adj)
    seen = set()
    for t in ts:
        label = t["label"]
        basis, mul = unpack(h, t)
        signature = tuple(sorted(map(tuple, t["entries"])))
        assert signature not in seen, (h, label)
        seen.add(signature)
        p = orbit_dimension(h, label, lambda _e, _v: (basis, mul))
        assert p == expected[label][0], (h, label, p, expected[label])
    counts.update(finite=1, vertices=len(ts))


def check_closed(h, data):
    sets = representatives(h)
    assert [tuple(map(tuple, t["standardWords"])) for t in data] == sets
    for t, words in zip(data, sets):
        basis, mul = unpack(h, t)
        assert words[0] == () and len(words) == len(basis)+1
        idx = {w: i for i, w in enumerate(words[1:])}
        for i, j in combinations_with_replacement(basis, 2):
            w = tuple(sorted(words[i+1] + words[j+1]))
            expected = {idx[w]: 1} if w in idx else {}
            assert mul[i, j] == expected, (h, words, i, j, mul[i, j], expected)
    return len(sets)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    inputs = [h for h in sample() if sum(h) <= 20]
    assert len(inputs) == 3942
    totals = Counter()
    outputs = query("--tables-jsonl", inputs)
    print("Checking radical powers, associativity and derivations.", flush=True)
    for h, data in zip(inputs, outputs):
        check_finite(h, data, totals)
    assert totals == dict(finite=315, vertices=2375, continuum=3618, empty=9), totals
    print("All 2375 labelled products agree in dimension across 315 finite diagrams.",
          flush=True)
    closed = query("--closed-tables-jsonl", inputs)
    count = sum(check_closed(h, ts) for h, ts in zip(inputs, closed))
    assert count == 9755, count
    print("All 9755 closed tables agree entry by entry with standard monomial products.")


if __name__ == "__main__":
    main()
