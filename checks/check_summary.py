"""Verify the short query from the full diagrams, then test very large chains."""
from collections import Counter
from functools import lru_cache
import json
from math import comb
import subprocess

from check_lean import LEAN, sample
from hasse import diagram, dimensions


def orbit(label, triple):
    p, law, deriv = triple
    return dict(label=label, presentation=p, law=law, derivations=deriv)


def expected(h):
    try:
        row, adj = diagram(h)
    except ValueError:
        return dict(kind="empty")
    if not row:
        return dict(kind="continuum")
    dims = dimensions(h, row, adj)
    minima = [v for v, children in adj.items() if not children]
    maxima = set(adj) - {w for children in adj.values() for w in children}
    largest = max(adj, key=lambda v: dims[v][0])
    closed, = minima
    assert {v for v in dims if dims[v][0] >= dims[largest][0]} == {largest}
    assert {v for v in dims if dims[v][2] >= dims[closed][2]} == {closed}

    @lru_cache(None)
    def paths(v):
        if not adj[v]:
            return {0}
        return {n+1 for w in adj[v] for n in paths(w)}

    lengths = sorted({n for v in maxima for n in paths(v)})
    ranked = all(len(paths(v)) == 1 for v in adj)
    paths.cache_clear()
    mixed = {v for v, children in adj.items() if len({dims[w][1] for w in children}) > 1}
    assert ranked == (not mixed) and (ranked or mixed == {"O4"}), (h, mixed)
    drops = [dims[v][1]-dims[w][1] for v in adj for w in adj[v]]
    return dict(kind="finite", row=row, classes=len(adj), covers=len(drops),
                components=len(maxima), largeDrops=sum(d > 1 for d in drops),
                chainLengths=lengths, ranked=ranked, largest=orbit(largest, dims[largest]),
                closed=orbit(closed, dims[closed]))


def chain(n, s):
    """At s = 0 take a single quadratic relation. Otherwise take a stretched algebra."""
    d = n + (s or (comb(n+1, 2)-1))
    m = n-1
    p0 = max(1, s)*m
    p1 = p0+comb(n, 2)

    def vertex(i, p):
        return orbit(str(i), (p, p+d*(d-n), n*d-p))

    return dict(kind="finite", row="F2" if s else "F3", classes=n, covers=m,
                components=1, largeDrops=m-1, chainLengths=[m], ranked=True,
                largest=vertex(m if s else n, p1), closed=vertex(0 if s else 1, p0))


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    inputs = sample()
    extra = {}
    for n in (10**6, 10**12, 10**30):
        for s in (0, 1, 10):
            h = (1, n) + ((1,)*s if s else (comb(n+1, 2)-1,))
            extra[h] = chain(n, s)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--summary-jsonl"],
        cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs+list(extra)))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs)+len(extra), (len(lines), lines[:1])
    totals = Counter()
    for h, line in zip(inputs+list(extra), lines):
        data = json.loads(line)
        want = extra[h] if h in extra else expected(h)
        assert data == want, (h, data, want)
        totals["extra" if h in extra else data["kind"]] += 1
    assert totals == {"extra": 9, "finite": 4380, "continuum": 3618, "empty": 9}
    print("Summaries agree on all 4380 finite diagrams through length 80, "
          "3618 infinite loci and 9 invalid inputs.")
    print("Checked nine further F2/F3 summaries with 10^6, 10^12 and 10^30 classes.")


if __name__ == "__main__":
    main()
