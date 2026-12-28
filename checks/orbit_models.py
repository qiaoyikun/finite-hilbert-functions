"""Small rational representatives from the paper for independent rank tests.

A relation is a dictionary from words in x, y, z, ... to coefficients.
All words are commutative. Quotient tables are built by eliminating the
ideal of relations inside the truncated polynomial algebra. The choice
of pivots is independent of the bases used in the formal proofs.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from string import ascii_lowercase

from check_tangent import chain, echelon, f7, f9, f10


def variables(n):
    if n > 26:
        raise ValueError("Use at most 26 variables for this small-table check.")
    return ("xyz" + ascii_lowercase[:23])[:n]


def words(vs, d):
    for letters in combinations_with_replacement(vs, d):
        yield "".join(letters)


def times(a, b):
    return "".join(sorted(a + b))


def quotient(n, e, relations):
    """Return the radical multiplication table in a quotient of order e."""
    vs = "".join(sorted(variables(n)))
    monomials = [m for d in range(1, e+1) for m in words(vs, d)]
    pos = {m: i for i, m in enumerate(monomials)}

    def rows():
        for g in relations:
            for i in range(e-min(map(len, g))+1):
                for m in words(vs, i):
                    yield {pos[times(a, m)]: c for a, c in g.items() if len(a)+i <= e}

    pivots = {min(v): v for v in echelon(rows())}
    basis = tuple(i for i in range(len(monomials)) if i not in pivots)

    @lru_cache(maxsize=None)
    def reduce(i):
        if i not in pivots:
            return {i: 1}
        v = defaultdict(int)
        for j, a in pivots[i].items():
            if j != i:
                for t, c in reduce(j).items():
                    v[t] -= a*c
        return {t: c for t, c in v.items() if c}

    mul = {}
    for i, j in combinations_with_replacement(basis, 2):
        m = times(monomials[i], monomials[j])
        mul[i, j] = mul[j, i] = reduce(pos[m]) if len(m) <= e else {}
    return basis, mul


def strings(e, s, label):
    a = e-s
    if s >= 2:
        r, k = map(int, label[1:-1].split(","))
        g = {"yy": 1}
        if r < a:
            g["x"*r+"y"] = -1
        if k <= r:
            g["x"*(s+k)] = -1
        return [g, {"x"*a+"y": 1}]
    d = int(label if s == 0 else label[1:])
    g = {"yy": 1, "x"*d: -1}
    if not s:
        return [g]
    line = {"x"*e: 1} if label[0] == "U" else {"x"*(e-1)+"y": 1}
    if label == "V2":
        line["x"*e] = 1
    return [g, line]


def scalar(e, d, label):
    # The coefficients of x^(d-i)y^i are normalized only up to affine
    # changes and scaling. A cubic with leading product x^3 can have
    # three, two or one distinct factors when e = d = 3.
    factors = {"3": {}, "21": {1: 1}, "111": {3: 1},
               "0": {}, "1": {2: 1}, "z": {3: 1},
               "z²": {4: 1}, "z(z-1)": {3: -1, 4: 1}}[label]
    return [{"x"*(d-i)+"y"*i: 1, "x"*e: -factors.get(i, 0)} for i in range(1, d+1)]


def cubic(e, label):
    if label == "S":
        return {"xxx": 1, "yyy": 1}
    i = int(label[1:])
    if label[0] == "D":
        return {"xyy": 1, "x"*i: 1}
    g = {"yyy": 1}
    if i < 2*e-2:
        g[{4: "xxxx", 5: "xxxy", 6: "xxxxx", 7: "xxxxy"}[i]] = 1
    return g


PENCILS = {
    "O1": ({"xx": 1, "yy": 1}, {"xx": 1, "zz": 1}),
    "O2": ({"xx": 1, "yy": 1}, {"xz": 1}),
    "O3": ({"xx": 1}, {"yz": 1}),
    "O4": ({"xx": 1, "yz": 1}, {"xz": 1}),
    "O5": ({"xx": 1}, {"yy": 1, "xz": 1}),
    "O6": ({"xx": 1}, {"yy": 1}),
    "O7": ({"xy": 1}, {"xz": 1}),
    "O8": ({"xx": 1}, {"xy": 1}),
}


def outputs(label):
    # Two quadratic forms give two scalar products on the first layer.
    # Polarization doubles the diagonal relative to cross coefficients.
    basis = range(5)
    mul = {(i, j): {} for i in basis for j in basis}
    for k, g in enumerate(PENCILS[label], 3):
        for pair, c in g.items():
            i, j = map("xyz".index, pair)
            mul[i, j][k] = mul[j, i][k] = c*(2 if i == j else 1)
    return basis, mul


def defect(label):
    r = int(label[1])
    q = {a*2: 1 for a in variables(r)}
    if r < 3:
        j = int(label[-1])
        q.update([{}, {"zzz": 1}, {"yyz": 1}, {"yyz": 1, "yzz": -1}][j])
    return q


def pair(e, label):
    a, sub = label
    c = {"S": {"yyy": 1, "zzz": 1}, "D": {"yyz": 1},
         "T": {"yyy": 1}, "O": {}}[a].copy()
    if sub != "0":
        m = {"S1": "xyz", "D1": "xzz", "T2": "xzz",
             "T1": "xyz", "O2": "xyz", "O1": "xyy"}[label]
        c[m] = 1
    return [{m: 1, "x"*e: -c.get(m, 0)} for m in words("xyz", 3) if m != "xxx"]


def model(h, row):
    if row == "F7":
        return f7
    if row == "F9" and len(h) > 3:
        return f9
    if row == "F10":
        return f10
    n = h[1] if len(h) > 1 else 0
    s = h[2:].count(1)

    def build(e, label):
        if row in ("field", "F1"):
            relations = []
        elif row == "F2":
            # Building the full truncation is unnecessary for a long chain.
            basis, mul, put = chain(e, n-1)
            for i in range(int(label)):
                put(e+1+i, e+1+i, {e: 1})
            return basis, mul
        elif row == "F3":
            relations = [{a*2: 1 for a in variables(int(label))}]
        elif row == "F4":
            relations = strings(e, s, label)
        elif row == "F5" or row == "F6":
            relations = scalar(e, 3 if row == "F5" else 4, label)
        elif row == "F8":
            relations = [cubic(e, label)]
        elif row == "F9":
            return outputs(label)
        elif row == "F11":
            relations = PENCILS[label] if e == 2 else [defect(label)]
        elif row == "F12":
            relations = pair(e, label)
        else:
            raise ValueError(row)
        return quotient(n, e, relations)
    return build
