"""Compare the Lean formulas with path counting on the independent Hasse diagrams."""
from collections import Counter
from functools import lru_cache
import json
from math import comb
import subprocess

from check_lean import LEAN, sample
from hasse import diagram


def counts(adj):
    """Polynomial by path length, where a maximal path starts at a source."""
    @lru_cache(None)
    def at(v):
        if not adj[v]:
            return Counter({0: 1})
        result = Counter()
        for w in adj[v]:
            for d, c in at(w).items():
                result[d + 1] += c
        return result

    profile = Counter()
    for v in set(adj) - {x for ys in adj.values() for x in ys}:
        profile.update(at(v))
    at.cache_clear()
    return profile


def answer(profile):
    return dict(kind="finite", profile=[[d, profile[d]] for d in sorted(profile)],
                chains=sum(profile.values()))


def expected(h):
    try:
        row, adj = diagram(h)
    except ValueError:
        return dict(kind="empty")
    return answer(counts(adj)) if row else dict(kind="continuum")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    n, a, k = 10**30, 1024, 1024
    binary = (1,) + (2,)*a
    extra = {
        (1, n, 1): answer({n-1: 1}),
        (1, n, comb(n+1, 2)-1): answer({n-1: 1}),
        binary: answer({a-1: 1}),
        binary + (1,): answer({a+1: a}),
        binary + (1,)*(2*a-2): answer({2*a-1: comb(2*a, a)//(a+1)}),
        (1, 3) + (2,)*(k-1): answer({k+3: 2*comb(k+3, 4)-comb(k+2, 2)+4}),
    }
    inputs = sample() + list(extra)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--chain-profile-jsonl"],
        cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        input="".join(json.dumps(h) + "\n" for h in inputs))
    lines = run.stdout.splitlines()
    assert len(lines) == len(inputs), (len(lines), lines[:1])
    totals = Counter()
    for h, line in zip(inputs, lines):
        data = json.loads(line)
        want = extra[h] if h in extra else expected(h)
        assert data == want, (h, data, want)
        totals["extra" if h in extra else data["kind"]] += 1
    assert totals == {"extra": 6, "finite": 4380, "continuum": 3618, "empty": 9}
    print("Maximal chain counts agree on all 4380 finite diagrams through length 80, "
          "3618 infinite loci and 9 invalid inputs.")
    print("Six larger F2, F3, F4 and F10 examples agree, including Catalan(1024).")


if __name__ == "__main__":
    main()
