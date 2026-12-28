"""Check the rank diagrams against the residual orders and an independent census.

The default exercises all output modes. Use --batch for JSONL alone or
--self to check the Python predictions without starting Lean.
"""
import argparse
import json
from pathlib import Path
import subprocess

from check_pencil_ranks import direct

LEAN = Path(__file__).resolve().parents[1] / "lean"


def expected(n, b, m=None):
    """Use the full strict lower sets, then compute the transitive reduction."""
    a = (m if m is not None else b) - b
    t = b - 2*a
    rec = dict(n=n, rank=b, active=m, residual=None)
    if b < 2 or a < 0 or n < b+a or t < 0:
        return dict(rec, kind="empty", classes=0, dimension=None, covers=0, adjacency=[])
    if t > 3:
        return dict(rec, kind="continuum", dimension=t-3, classes=None, covers=None, adjacency=None)
    labels = {0: [], 1: [], 2: ["simple", "double"], 3: ["O1", "O2", "O3", "O4", "O5"]}[t]
    down = {0: [], 1: [], 2: [[1], []], 3: [[1, 2, 3, 4], [2, 3, 4], [4], [4], []]}[t]
    below = {x: {labels[j] for j in ds} for x, ds in zip(labels, down)}
    if (m is None and n > b) or (a and t >= 2):
        below["raised"] = below[labels[0]].copy()
        labels.insert(1, "raised")
    if a:
        for lower in below.values():
            lower.add("scalar")
        below["scalar"] = set()
        labels.append("scalar")
    rows = [[x, [y for y in labels if y in below[x] and
                 not any(y in below[z] for z in below[x])]] for x in labels]
    return dict(rec, kind="finite", classes=len(rows), dimension=0,
                covers=sum(len(s) for _, s in rows), adjacency=rows)


def run(mode, *args, data=""):
    cmd = ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--rank-diagram"+mode]
    out = subprocess.run(cmd + list(map(str, args)), input=data, text=True,
                         cwd=LEAN, capture_output=True, encoding="utf-8")
    if out.returncode:
        raise RuntimeError(out.stderr + out.stdout)
    return out.stdout.splitlines()


def cases():
    count = 0
    for (n, b, _, m), (total, dim) in direct(False):
        row = expected(n, b, m)
        assert row["classes"] == (None if dim else total) and row["dimension"] == dim, row
        count += 1
    ns = [(n, b) for n in range(16) for b in range(n+3)]
    inputs = ns + [(n, b, m) for n, b in ns for m in range(n+3)]
    huge = 10**80
    inputs += [(huge, b) for b in (0, 1, 2, 3, huge, huge+1)]
    inputs += [(3*huge+t, 2*huge+t, 3*huge+t) for t in range(5)]
    sizes = {(row["classes"], row["covers"]) for args in inputs
             if (row := expected(*args))["kind"] == "finite"}
    assert sizes == {(1, 0), (2, 1), (3, 2), (4, 3), (5, 5), (6, 6), (7, 7)}
    print(f"Seven diagrams, {len(inputs)} queries, {count} independent census comparisons.")
    return inputs


def batch(inputs):
    requests = [(json.dumps(q), expected(*q)) for q in inputs]
    bad = ["not-json", "{", "[]", "[1]", "[4,2,3,4]", "[-1,2]", "[3,2.5]", "[true,2]",
           '["2",2]', "[null,2]", "{}", "null"]
    for s in bad:
        requests.extend([(s, None), ("[8,5,6]", expected(8, 5, 6))])
    rows = run("-jsonl", data="".join(s+"\n" for s, _ in requests))
    assert len(rows) == len(requests), (len(rows), len(requests), rows[:1])
    for (s, want), row in zip(requests, rows):
        got = json.loads(row)
        if want is None:
            assert set(got) == {"error"} and got["error"], (s, got)
        else:
            assert got == want, (s, got, want)
    print(f"JSONL passed for {len(inputs)} queries and {len(bad)} errors with recovery.")


def single():
    for q in [(0, 0), (3, 2, 3), (2, 2), (3, 2), (5, 4, 5), (3, 3),
              (4, 3), (8, 5, 6), (4, 4)]:
        e = expected(*q)
        lines = run("-json", *q)
        assert len(lines) == 1 and json.loads(lines[0]) == e, (q, lines, e)
        first = f"(1,{q[0]},2)    normal rank {q[1]}"
        if len(q) == 3:
            first += f"    active dimension {q[2]}"
        summary = {"empty": "No classes", "finite": f"Classes {e['classes']}    dimension 0",
                   "continuum": f"Continuum many classes    dimension {e['dimension']}"}[e["kind"]]
        want = [first, summary]
        if e["adjacency"] is not None:
            want.append(f"Covers {e['covers']}")
            want.extend(x+" → "+("  ".join(y) or "∅") for x, y in e["adjacency"])
        got = run("", *q)
        assert got == want, (q, got, want)
    print("JSON and text passed for all nine cases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self", action="store_true", help="check Python only")
    parser.add_argument("--batch", action="store_true", help="omit the single-query calls")
    options = parser.parse_args()
    queries = cases()
    if not options.self:
        batch(queries)
        if not options.batch:
            single()
