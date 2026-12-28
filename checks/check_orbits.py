"""Compare every labelled dimension and cover drop through length 80.

Lean computes from the classified vertex. Python propagates from the
minimum along the arrows and checks agreement of the resulting path sums.
Small rational multiplication tables give a separate check by solving
all Leibniz equations. Run after building the Lean project.
"""
from collections import Counter
import json
import subprocess

from check_lean import LEAN, sample
from check_tangent import orbit_dimension
from orbit_models import model
from hasse import diagram, dimensions


def compare(h, data, totals):
    try:
        row, adj = diagram(h)
    except ValueError:
        assert data == {"kind": "empty"}, (h, data)
        totals["empty"] += 1
        return
    if not row:
        assert data == {"kind": "continuum"}, (h, data)
        totals["continuum"] += 1
        return
    assert data["kind"] == "finite"
    vs, es = data["vertices"], data["arrows"]
    expected = dimensions(h, row, adj)
    got = {v["label"]: (v["presentation"], v["law"], v["derivations"]) for v in vs}
    assert len(got) == len(vs) and got == expected, (h, got, expected)
    assert all(min(p) >= 0 for p in got.values())
    assert len(es) == sum(map(len, adj.values()))
    assert {(a["source"], a["target"]) for a in es} == {(v, w) for v in adj for w in adj[v]}
    for a in es:
        (p, l, r), (q, m, s) = got[a["source"]], got[a["target"]]
        assert a["drop"] == p-q == l-m == s-r > 0, (h, a)
    b = (h[1]-2 if row in ("F2", "F3") else
         int(h == (1, 3, 2) or row in ("F11", "F12")))
    large = sorted(a["drop"] for a in es if a["drop"] > 1)
    assert large == list(range(2, b+2)), (h, large)
    if sum(h) <= 20:
        table = model(h, row)
        totals["small"] += 1
        for v, t in got.items():
            check = orbit_dimension(h, v, table)
            assert check == t[0], (h, v, t, check)
            totals["matrices"] += 1
    totals.update(finite=1, vertices=len(vs), arrows=len(es), large=b)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    inputs = sample()
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--dimensions-jsonl"],
        cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (len(lines), len(inputs), lines[:1])
    totals = Counter()
    for h, line in zip(inputs, lines):
        compare(h, json.loads(line), totals)
    assert totals["finite"] == 4380 and totals["continuum"] == 3618 and totals["empty"] == 9
    assert totals["vertices"] == 129300 and totals["arrows"] == 157332
    assert totals["small"] == 315 and totals["matrices"] == 2375
    print(f"Verified {totals['vertices']} triples and {totals['arrows']} cover drops in "
          f"{totals['finite']} diagrams through length 80.")
    print(f"{totals['large']} covers have drop greater than one. All large drops have "
          "multiplicity one in their diagram and form an interval starting at two.")
    print(f"Checked {totals['matrices']} labelled orbits by rational Leibniz matrices "
          "for all 315 finite functions through length 20.")
    print(f"Checked {totals['continuum']} infinite cases and {totals['empty']} invalid inputs.")


if __name__ == "__main__":
    main()
