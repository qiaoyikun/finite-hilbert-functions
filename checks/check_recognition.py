"""Verify recognition from the two counts and the two closed-class dimensions.

Use the Python Hasse diagrams and their dimension drops as the input
oracle. Check the six selectors, invalid data and large compressed rows.
"""
from math import comb

from check_inverse import expand
from check_table import finite_of_length
from check_tables import query
from hasse import diagram, dimensions


def observations(length, vertices, edges, automorphisms):
    law = (length - 1)**2 - automorphisms
    return dict(length=length, classes=vertices, covers=edges, orbit=law,
                automorphisms=automorphisms)


def requests(row):
    for name in ("classes", "covers"):
        count = row[name]
        yield name, "aut", row["length"], count, row["automorphisms"]
        yield name, "orbit", row["length"], count, row["orbit"]
        yield name, "both", count, row["orbit"], row["automorphisms"]


def small(last):
    data = {}
    bad = set()
    cases = 0
    for length in range(1, last + 1):
        for h in finite_of_length(length):
            name, graph = diagram(h)
            bottom, = (a for a, targets in graph.items() if not targets)
            dims = dimensions(h, name, graph)
            p, o, r = dims[bottom]
            assert r == max(t[2] for t in dims.values())
            row = observations(length, len(graph), sum(map(len, graph.values())), r)
            assert row["orbit"] == o and p == (h[1] if length > 1 else 0)*(length-1)-r
            cases += 1
            for x in requests(row):
                assert x not in data, (x, h, data.get(x))
                data[x] = (row, tuple(h))
                # Dimension perturbation stays at fixed length for aut and orbit.
                # For both, the new sum is a nonsquare when length > 1.
                if x[1] != "both" or length > 1:
                    bad.add((*x[:-1], x[-1]+1))
    bad.difference_update(data)
    for name in ("classes", "covers"):
        for z in ("aut", "orbit", "both"):
            bad.add((name, z, 0, 2, 3))
    assert not bad.intersection(data)
    return cases, data, bad


def large():
    n = 10**30
    d = n*(n+3)//2 - 1

    def runs(start, twos, ones):
        return dict(start=start, twos=twos, ones=ones)

    for a, e in [(1, n), (n, 1), (2, 76), (5, 10), (10, 5)]:
        l = comb(a+e, min(a, e))
        yield observations(l, 1, 0, a*(l-1)), dict(full=[a, e])
    yield observations(n+2, n, n-1, n*n+1), runs([1,n], 0, 1)
    yield observations(d+1, n, n-1, n*d-(n-1)), runs([1,n,d-n], 0, 0)
    yield observations(4*n-1, n*(n+3)//2, n*n+n-1, 6*n-2), runs([1,2], n-1, 2*n-2)
    yield observations(2*n+6, 6*(n+2)-2, 12*(n+2)-11, 3*n+12), runs([1,3], n+1, 0)
    yield observations(n+6, 18, 31, n+13), runs([1,3,2], 0, n)
    yield observations(n+10, 10, 13, n+27), runs([1,3,6], 0, n)


def check():
    cases, data, bad = small(120)
    giant = {x: (row, expected) for row, expected in large() for x in requests(row)}
    malformed = [["size","aut",1,1,0], ["covers","der",5,1,4], [],
                 ["covers","orbit",3,1], ["classes","both",1,0,-1]]
    inputs = list(data) + sorted(bad) + malformed + list(giant)
    for x, result in zip(inputs, query("--recognize-jsonl", inputs)):
        if isinstance(x, list):
            assert result.get("error"), (x, result)
        elif x in bad:
            assert result is None, (x, result)
        else:
            row, expect = data[x] if x in data else giant[x]
            assert result is not None and "solution" in result, (x, result)
            solution = result.pop("solution")
            assert result == row, (x, row, result)
            assert (expand(solution) if x in data else solution) == expect, (x, solution, expect)
    print(f"{cases:,} finite functions through length 120, {len(data):,} recoveries, "
          f"{len(bad):,} rejections, {len(malformed)} malformed inputs, "
          f"{len(giant)} large compressed recoveries")


if __name__ == "__main__":
    check()
