"""Compare both terminal input paths with direct integer computations."""
from math import comb
from check_tables import query
from hasse import diagram


def binomial(n, d):
    return comb(n+d-1, d)


def profile(n, d, q):
    return [binomial(n, i) for i in range(d)]+[q]


def reference(n, d, q):
    r = binomial(n, d)-q
    length = comb(n+d-1, d-1)+q
    dim = length-1
    mu = max(0, r*q+1-n*n)
    p = min(r*q, n*n-1)
    law = p+(dim-n)*dim
    auto = dim*dim-law
    v = e = "continuum"
    if mu == 0:
        if max(n, d) <= 100:
            row, adj = diagram(tuple(profile(n, d, q)))
            assert row is not None
            v, e = len(adj), sum(map(len, adj.values()))
        elif r == 0:
            v, e = 1, 0
        else:
            assert d == 2 and min(q, r) == 1
            v, e = n, n-1
    return dict(n=n, d=d, q=q, r=r, length=length, modality=mu, classes=v, covers=e,
                maxPresentation=p, maxLaw=law, minAut=auto)


def check(expanded, triples, bad):
    flag = "--terminal-h-jsonl" if expanded else "--terminal-jsonl"
    args = [profile(*t) for t in triples] if expanded else triples
    out = query(flag, args+bad+[args[0]])
    for t, data in zip(triples, out):
        assert data == reference(*t), (t, data, reference(*t))
    for x in bad:
        rejected = next(out)
        assert "error" in rejected, (x, rejected)
    assert next(out) == reference(*triples[0])
    print(f"{flag} passed for {len(triples)} terminal profiles and {len(bad)} rejected inputs.")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    triples = [(n, d, q) for n in range(1, 11) for d in range(2, 9)
               for q in range(1, binomial(n, d)+1)]
    more = [(n, d, q) for n, d in [(2, 100), (3, 26), (20, 2), (40, 6), (12, 17)]
            for q in (1, 2, binomial(n, d)//2, binomial(n, d)-1, binomial(n, d))]
    huge = [(n, d, q) for n, d in [(2, 10**30), (10**30, 2), (10**20, 7), (6, 10**20)]
            for q in (1, 2, binomial(n, d)//2, binomial(n, d)-1, binomial(n, d))]
    bad = [[], [1], [1, 2], [0, 2, 1], [3, 1, 3], [2, 3, 0], [4, 2, 11],
           [-1, 2, 1], ["4", 2, 1], [4, 2, 2.5], [3, 2, 1, 1], None]
    malformed = [[], [1], [1, 2], [1, 0, 1], [1, 2, 2, 2], [1, 2, 3, 5],
                 [1, 4, 0], [2, 4, 1], [1, 3, 6, 1, 1], ["1", 3, 2], None]
    check(False, triples+more+huge, bad)
    check(True, triples+more, malformed)


if __name__ == "__main__":
    main()
