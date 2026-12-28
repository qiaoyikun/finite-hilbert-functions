"""Check the closed-count CLI against exact integer product coefficients."""
from math import prod
from pathlib import Path
import json
import subprocess


def counts(n):
    """Encode the polynomial in base 2^(n+1). There can be no carries."""
    bits = n + 1
    product = prod(1 + (1 << (bits*i)) for i in range(1, n+1))
    mask = (1 << bits) - 1
    return [(product >> (bits*r)) & mask for r in range(n*(n+1)//2+1)]


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    lean = Path(__file__).resolve().parents[1] / "lean"
    cases = {}
    for n in range(1, 33):
        a = counts(n)
        top = n*(n+1)//2
        assert sum(a) == 1 << n and a == a[::-1]
        assert all((v == 1) == (min(r, top-r) <= 2) for r, v in enumerate(a))
        cases[1, n] = a[0]
        for r, v in enumerate(a[1:], 1):
            cases[1, n, r] = v
        for r in (0, top+1, top+2):
            cases[1, n, r] = 0
    cases[1, 100, 2525] = counts(100)[2525]
    for n in (10**6, 10**12):
        top = n*(n+1)//2
        small = counts(24)
        for r in (1, 2, 3, 4, 7, 12, 24):
            cases[1, n, r] = cases[1, n, top-r] = small[r]
        cases[1, n, top] = 1
        cases[1, n, top+1] = 0
    for h in ((1, 0, 2), (1, 0, 0), (0, 1, 1), (2, 3, 3)):
        cases[h] = 0

    run = subprocess.run(
        ["lake", "env", "lean", "--run", "Checks/Hasse.lean", "--closed-count-jsonl"],
        cwd=lean, input="".join(json.dumps(h) + "\n" for h in cases),
        stdout=subprocess.PIPE, text=True, encoding="utf-8", check=True)
    lines = run.stdout.splitlines()
    assert len(lines) == len(cases), (len(lines), len(cases), lines[:1])
    for line, (h, expected) in zip(lines, cases.items()):
        assert int(line) == expected, (h, line, expected)
    print(f"Lean and integer product coefficients agree for {len(cases)} inputs.")
    print("All quadratic sizes through 32 variables, central coefficient in 100 "
          "variables, both ends in 10^6 and 10^12 variables, and invalid lists.")
    print("Closed count for (1,100,2525)", cases[1, 100, 2525])


if __name__ == "__main__":
    main()
