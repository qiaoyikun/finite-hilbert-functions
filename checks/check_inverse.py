"""Check the inverse calculator against independent enumeration and Hasse edges."""
from collections import Counter, defaultdict
import csv
from math import comb, isqrt
import subprocess

from check_lean import LEAN
from check_table import finite_of_length
from check_tables import query
from hasse import diagram


def expand(f):
    if "full" in f:
        assert set(f) == {"full"}
        n, d = f["full"]
        assert n > 0 and d > 0
        return tuple(comb(n+j-1, j) for j in range(d+1))
    assert set(f) == {"start", "twos", "ones"}
    assert f["twos"] >= 0 and f["ones"] >= 0
    return tuple(f["start"]) + (2,)*f["twos"] + (1,)*f["ones"]


def inverse_samples():
    n = 10**30
    l = n*(n+3)//2

    def runs(xs, t, s):
        return dict(start=xs, twos=t, ones=s)

    return {
        (3003, 1, 0): [dict(full=[k, d]) for k, d in
                       [(1, 3002), (2, 76), (5, 10), (6, 8), (8, 6), (10, 5), (76, 2), (3002, 1)]],
        (n+2, n, n-1): [runs([1, n], 0, 1)],
        (l, n, n-1): [runs([1, n], 0, l-n-1), runs([1, n, l-n-1], 0, 0)],
        (2*n+1, n, n-1): [runs([1, n], 0, n), runs([1, 2], n-1, 0)],
        (n, 5, 5): [runs([1, 2], 1, n-5), runs([1, 2, 3, 4], 0, n-10)],
        (4*n-1, n*(n+3)//2, n*n+n-1): [runs([1, 2], n-1, 2*n-2)],
        (1, n, n-1): [],
        (n, 9, 12): [],
    }


def inverse_checks(last):
    by_data = defaultdict(set)
    recovery = {}
    requests = set()
    for l in range(last+1):
        counts = Counter()
        for h in finite_of_length(l):
            _, g = diagram(h)
            v, e = len(g), sum(map(len, g.values()))
            by_data[l, v, e].add(h)
            counts[v, e] += 1
            requests.update((l, v, j) for j in (max(e-1, 0), e, e+1))
        one = sum(c == 1 for c in counts.values())
        recovery[l] = (len(counts), len(counts)-one, one)
        if l <= 21:
            requests.update((l, v, e) for v in range(32) for e in range(48))
    special = inverse_samples()
    requests = sorted(requests | special.keys())
    answers = query("--inverse-jsonl", requests)
    totals = Counter()
    for key, actual in zip(requests, answers):
        if key in special:
            assert actual == special[key], (key, actual)
            continue
        fs = [expand(f) for f in actual]
        assert len(fs) == len(set(fs)) and set(fs) == by_data.get(key, set()), (key, fs)
        totals[bool(fs)] += 1
    assert totals[True] == len(by_data)
    print(f"Inverse queries passed for {totals[True]} attained and {totals[False]} impossible triples.")
    print(f"Checked all {sum(map(len, by_data.values()))} finite functions through length {last},"
          f" plus {len(special)} compressed queries.")
    return recovery


def recovery_checks(data):
    for l in (10**6, 10**12, 10**30, 10**30+1, (10**30+1)*(10**30+4)//2):
        orders = l+(l+1)//4+(l%2 == 0)+(l%6 in (2, 4))
        ambiguous = 3+l%2+(isqrt(8*l+9)**2 == 8*l+9)
        data[l] = (orders, ambiguous, orders-ambiguous)
    run = subprocess.run(["lake", "env", "lean", "--run", "Checks/Hasse.lean",
                          "--recovery", *map(str, data)], cwd=LEAN,
                         capture_output=True, text=True, check=True)
    rows = list(csv.reader(run.stdout.splitlines()))
    assert rows[0] == ["length", "orders", "ambiguous", "recoverable"]
    assert [tuple(map(int, row)) for row in rows[1:]] == [(l, *values) for l, values in data.items()]
    print("Recovery counts passed for all small lengths and five large lengths.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    recovery_checks(inverse_checks(120))
