"""List the classes and covers at fixed Hilbert function (Theorem 1.1).

All arrows run from a class to its immediate proper specializations.
JSON and DOT need only the standard library. For a PDF use, for example,
    python3 -B hasse.py --format dot 1 3 2 1 | dot -Tpdf -o example.pdf
"""
from argparse import ArgumentParser
from json import dumps

from finite_type import family


def diagram(h):
    """Return (row, adjacency list) on the finite list and (None, {}) off it."""
    h = tuple(h)
    kind = family(h)  # also checks admissibility
    if kind is None:
        return None, {}
    adj = {}

    def join(src, *targets):
        adj.setdefault(src, []).extend(targets)
        for target in targets:
            adj.setdefault(target, [])

    def levels(*layers):
        """Join every member of one layer to every member of the next."""
        previous = ()
        for layer in layers:
            current = (layer,) if isinstance(layer, str) else tuple(layer)
            for vertex in current:
                join(vertex)
            for vertex in previous:
                join(vertex, *current)
            previous = current

    def edges(spec):
        for line in spec.split():
            join(*line.split(","))

    if h == (1,):
        return "field", {"C": []}
    n, e = h[1], len(h) - 1
    s = h[2:].count(1)
    if kind == "full truncation":
        return "F1", {"T": []}
    if h[2] == 1:
        levels(*(str(r) for r in reversed(range(n))))
        return "F2", adj
    if kind == "single quadratic relation with zero cubics":
        levels(*(str(r) for r in range(n, 0, -1)))
        return "F3", adj

    if n == 2:
        if h[2] == 2:
            a = e - s
            if s == 0:
                levels(*(str(i) for i in range(2, e + 2)))
            elif s == 1:
                levels(*(f"U{i}" for i in range(2, e + 1)))
                levels(*(f"V{i}" for i in range(2, e + 2)))
                for i in range(2, e + 1):
                    join(f"U{i}", f"V{i}")
            else:
                for r in range(1, a + 1):
                    for k in range(1, r + 2):
                        v = f"({r},{k})"
                        if r < a:
                            join(v, f"({r+1},{k})")
                        if k <= r:
                            join(v, f"({r},{k+1})")
            return "F4", adj
        if h[3] == 1:
            if s == 1:
                levels("111", "21", "3")
            else:
                levels("z", "1", "0")
            return "F5", adj
        if h[3] == 4:
            levels("z(z-1)", ("z²", "z"), "1", "0")
            return "F6", adj
        if h[3] == 2:
            join("O*", "C*", "R*", "O+")
            join("O+", "C+", "R+", "O0")
            join("O0", "C0", "R0", "Dw")
            for letter in ("C", "R"):
                join(letter + "*", "D*", letter + "+")
                join(letter + "+", letter + "0", "Dw")
                join(letter + "0", "Dv")
            levels("D*", "Dw", "Dv", "D0")
            if s >= 4:
                levels("D*", "D'", "Dv")
            return "F7", adj
        if h[3] == 3:
            levels("S", *(f"D{i}" for i in range(4, e + 2)))
            levels(*(f"T{i}" for i in range(4, 2*e - 1)))
            for i in range(4, e + 2):
                join(f"D{i}", f"T{i}")
            return "F8", adj

    if h in ((1, 3, 2), (1, 3, 4)):
        levels("O1", "O2", ("O3", "O4"), "O5", "O6", "O8")
        levels("O4", "O7", "O8")
        return ("F9" if h[2] == 2 else "F11"), adj
    if n == 3 and h[2] == 2:
        if s:
            edges("""
                R2,R1,A2 R1,R0,A1 A2,A1,B2 S1,B2,D1,S0
                R0,A0,Cg A1,A0,Cg,B1 B2,Cg,B1 D1,Cg,D0 S0,B1,D0
                A0,Ch,B0 Cg,Ch,Ct B1,B0,Ct D0,Ct
                Ch,Ca B0,Ca Ct,Ca Ca,C0
            """)
            return "F9", adj
        # The first index of p:label is the layer of Proposition 5.2.
        k = e
        for p in range(2, k):
            prefix = f"{p}:"
            levels(prefix+"22", prefix+"21", (prefix+"20", prefix+"11"),
                   prefix+"10", prefix+"00")
            for label in ("22", "21", "20", "11", "10", "00"):
                sign = "+" if p == k-1 and label not in ("21", "11") else ""
                join(prefix+label, f"{p+1}:{label}{sign}")
        for spec in ("22+ 22- 21", "22- 20+", "21 20+ 11", "20+ 20- 10+",
                     "11 10+", "20- 10-", "10+ 10- 00+", "10- 00-", "00+ 00-"):
            join(*(f"{k}:{label}" for label in spec.split()))
        return "F10", adj
    if h == (1, 3, 5, 7):
        levels("E3", "E2,1", "E2,0", "E1,3", "E1,2", "E1,1", "E1,0")
        return "F11", adj
    if n == 3 and h[2] == 6:
        levels("S1", ("S0", "D1"), ("D0", "T2"), "T1", ("T0", "O2"), "O1", "O0")
        return "F12", adj
    raise AssertionError(f"Unhandled finite function {h}")


def dimensions(h, row, adj):
    """Recover all dimensions from the closed class and edge drops.

    Return triples in presentation, law, derivation order. Check every
    path to the minimum without enumerating all paths or using recursion.
    """
    if not row:
        raise ValueError("An orbit table requires a nonempty finite row.")
    h = tuple(h)
    n = h[1] if len(h) > 1 else 0
    d, e, s = sum(h)-1, len(h)-1, h[2:].count(1)
    pencil = h in ((1, 3, 2), (1, 3, 4))
    if row in ("field", "F1"):
        base = 0
    elif row == "F2":
        base = (n-1)*s
    elif row == "F3":
        base = n-1
    elif row == "F4":
        base = e-s-1 if s <= 1 else s
    elif row in ("F5", "F6", "F7"):
        base = s
    elif row == "F8":
        base = e-2
    elif pencil:
        base = 3
    elif row == "F9":
        base = 2*(e-1)
    elif row == "F10":
        base = 3*(e-1)
    elif row == "F11":
        base = 5
    elif row == "F12":
        base = 2*s
    else:
        raise ValueError(f"Unknown row {row}")

    def drop(v, w):
        if row == "F2":
            return n-int(v)
        if row == "F3":
            return n-int(v)+1
        if pencil and (v, w) == ("O4", "O7"):
            return 2
        if (v, w) in (("E1,1", "E1,0"), ("O1", "O0")):
            return 2
        return 1

    stack = [v for v, children in adj.items() if not children]
    if len(stack) != 1:
        raise ValueError("Expected exactly one minimum.")
    parents = {v: [] for v in adj}
    for v, children in adj.items():
        for w in children:
            parents[w].append(v)
    p = {stack[0]: base}
    while stack:
        w = stack.pop()
        for v in parents[w]:
            number = p[w]+drop(v, w)
            if v not in p:
                p[v] = number
                stack.append(v)
            elif p[v] != number:
                raise ValueError(f"Inconsistent drops at {v} for {h}")
    if len(p) != len(adj):
        raise ValueError("Some vertices do not specialize to the minimum.")
    return {v: (p[v], p[v]+d*(d-n), n*d-p[v]) for v in adj}


def dot(h, adj, dims=None):
    """Serialize the directed cover graph, retaining isolated vertices."""
    quote = lambda s: dumps(s, ensure_ascii=False)
    yield "digraph H {"
    yield '  graph [rankdir=TB, labelloc=t, label=' + quote(f"H = {tuple(h)}") + "];"
    yield '  node [shape=ellipse, fontname="Helvetica", fontsize=12];'
    yield '  edge [arrowsize=0.65];'
    for v, targets in adj.items():
        info = ' [label=' + quote(f"{v}\np = {dims[v][0]}") + ']' if dims else ''
        yield f"  {quote(v)}{info};"
        for w in targets:
            weight = f' [label="{dims[v][0]-dims[w][0]}"]' if dims else ''
            yield f"  {quote(v)} -> {quote(w)}{weight};"
    yield "}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("H", nargs="+", type=int)
    parser.add_argument("--format", default="text", choices=("text", "json", "dot"))
    parser.add_argument("--dimensions", action="store_true",
                        help="Add orbit dimensions and cover drops.")
    args = parser.parse_args()
    try:
        row, adj = diagram(args.H)
    except ValueError as err:
        parser.error(str(err))
    if not row:
        if args.format == "dot":
            parser.error("Continuum many classes. There is no finite diagram.")
        if args.format == "json":
            print(dumps({"H": args.H, "classes": "continuum", "covers": None}))
        else:
            print("Continuum many classes.")
        return
    count = sum(map(len, adj.values()))
    dims = dimensions(args.H, row, adj) if args.dimensions else None
    if args.format == "dot":
        print(*dot(args.H, adj, dims), sep="\n")
    elif args.format == "json":
        data = {"H": args.H, "row": row, "classes": len(adj),
                "cover_count": count, "covers": adj}
        if dims:
            data["vertices"] = [dict(label=v, presentation=p, law=l, derivations=r)
                                for v, (p, l, r) in dims.items()]
            data["arrows"] = [dict(source=v, target=w, drop=dims[v][0]-dims[w][0])
                              for v in adj for w in adj[v]]
        print(dumps(data, indent=2, ensure_ascii=False))
    else:
        print(f"{row}   {len(adj)} classes   {count} covers")
        if dims:
            print("Label\tPresentation\tLaw\tDerivations")
            for vertex, triple in dims.items():
                print(vertex, *triple, sep="\t")
            print("\nSource\tTarget\tDrop")
            for v, targets in adj.items():
                for w in targets:
                    print(v, w, dims[v][0] - dims[w][0], sep="\t")
        else:
            for vertex, targets in adj.items():
                print(vertex + (" -> " + "  ".join(targets) if targets else ""))


if __name__ == "__main__":
    main()
