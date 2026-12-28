"""Test Theorem 1.1 and the combinatorics of the rendered cover lists.

These checks do not establish the orbit equations or prove any degeneration.
Run with assertions enabled, using Python 3.9+.
"""
from collections import Counter
from functools import lru_cache

from check_table import admissible, finite_of_length
from hasse import diagram


def sizes(row, h):
    """Counts from the table and edge counts from the diagram shapes."""
    if row in ("field", "F1"):
        return 1, 0
    n = h[1]
    s = h[2:].count(1)
    if row in ("F2", "F3"):
        return n, n-1
    if row == "F4":
        a = h.count(2)
        if s == 0:
            return a, a-1
        if s == 1:
            return 2*a+1, 3*a-1
        return a*(a+3)//2, a*a+a-1
    if row == "F5":
        return 3, 2
    if row == "F6":
        return 5, 5
    if row == "F7":
        return (13, 22) if s == 2 else (14, 24)
    if row == "F8":
        u = h.count(3)-1
        return 3*u, 4*u-2
    if row == "F9":
        return (8, 9) if s == 0 else (18, 31)
    if row == "F10":
        k = h.count(2)+1
        return 6*k-2, 12*k-11
    if row == "F11":
        return (8, 9) if h[2] == 4 else (7, 6)
    if row == "F12":
        return 10, 13
    raise AssertionError((row, h))


def test_graph(h, row, adj):
    edges = [(v, w) for v in adj for w in adj[v]]
    assert (len(adj), len(edges)) == sizes(row, h), (row, h, len(adj), len(edges))
    assert len(edges) == len(set(edges))
    assert all(w in adj for v, w in edges)
    assert sum(not targets for targets in adj.values()) == 1
    tops = set(adj) - {w for v, w in edges}
    if row == "F9" and len(h) > 3:
        assert tops == {"R2", "S1"}
    else:
        assert len(tops) == 1

    active = set()

    @lru_cache(None)
    def below(v):
        assert v not in active, ("cycle", h, v)
        active.add(v)
        result = set(adj[v])
        for w in adj[v]:
            result.update(below(w))
        active.remove(v)
        return result

    for v in adj:
        below(v)
        # No immediate successor is reached through any other successor.
        for w in adj[v]:
            assert not below(w).intersection(adj[v]), ("transitive edge", h, v, w)
    if row == "F9" and len(h) > 3:
        assert sum(len(below(v)) for v in adj) == 100
    if row == "F4" and h[-2:] == (1, 1):
        coords = {v: tuple(map(int, v[1:-1].split(","))) for v in adj}
        for v, (r, k) in coords.items():
            assert below(v) == {w for w, (i, j) in coords.items()
                                if w != v and r <= i and k <= j}


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    totals = Counter()
    seen = set()
    count = 0
    for length in range(1, 81):
        long_vertices = long_edges = 0
        for h in finite_of_length(length):
            row, adj = diagram(h)
            test_graph(h, row, adj)
            seen.add(row)
            totals[length] += len(adj)
            count += 1
            if row == "F4" and h[-2:] == (1, 1):
                long_vertices += len(adj)
                long_edges += sum(map(len, adj.values()))
        m = (length+1)//4
        if m >= 2:
            assert long_vertices == m*(m+1)*(m+5)//6 - 2
            assert long_edges == m*(m+1)*(m+2)//3 - m - 1
    assert seen == {"field"} | {f"F{i}" for i in range(1, 13)}
    # Independent reference: Poonen, corrected version, Table 2, local column.
    assert [totals[length] for length in range(1, 7)] == [1, 1, 2, 4, 9, 25]
    small = {h for length in range(1, 21) for h in finite_of_length(length)}
    for h in admissible((1,), 19):
        assert bool(diagram(h)[1]) == (h in small)
    assert diagram((1, 3, 4))[1] == diagram((1, 3, 2))[1]
    assert diagram((1, 3, 2, 1))[1] == diagram((1, 3, 2, 1, 1))[1]
    print(f"Checked {count} finite diagrams through length 80.")
    print("All size, cover, reachability and small-length checks passed.")


if __name__ == "__main__":
    main()
