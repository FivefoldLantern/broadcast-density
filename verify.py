"""Check three published patterns, three alternative patterns and the (4,4) bound.

The earlier patterns are from Figure 25 of Cervantes and Harris. Their
feasibility was established in Theorem 8 of Bakhodirkhodzhaev (v3.0.3).

Run with Python 3.9+ and no dependencies: python -B verify.py
The infinite graph is never folded to a finite quotient when computing distances.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import product

DIRECTIONS = "NESW"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def neighbors(vertex):
    x, y, d = vertex
    if d in "NS":
        yield x, y, "E"
        yield x, y, "W"
        yield (x, y + 1, "S") if d == "N" else (x, y - 1, "N")
    else:
        yield x, y, "N"
        yield x, y, "S"
        yield (x + 1, y, "W") if d == "E" else (x - 1, y, "E")


def ball(root):
    """Every vertex at distance < 4 with its signal contribution."""
    signal = {root: 4}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        if signal[v] > 1:
            for u in neighbors(v):
                if u not in signal:
                    signal[u] = signal[v] - 1
                    queue.append(u)
    require(Counter(signal.values()) == {4: 1, 3: 3, 2: 5, 1: 8}, "wrong shells")
    return signal


# Rows go down the page. The last row is followed by row 0 shifted
# 'left' positions to the left. N,E,S,W denote transmitters. '.' is empty.
# The first three entries are coordinate readings of Cervantes & Harris, Fig. 25.
# Each tuple holds (threshold, left shift, block, density, signal histogram).
PLANS = {
    "25a": (2, 1, ("N.N..", ".S.NN", "...WE", "E.E.."),
            (9, 80), {2: 13, 3: 28, 4: 28, 5: 9, 6: 2}),
    "25b": (3, 4, ("WS.W..E.NE.WS.",),
            (1, 7), {3: 10, 4: 21, 5: 16, 6: 9}),
    "25c": (4, 11, ("..WNE.WSE.WNE.WNE.",),
            (1, 6), {4: 26, 5: 13, 6: 28, 7: 5}),
    "A": (2, -1, ("N..S.",), (1, 10), {2: 6, 3: 6, 4: 8}),
    "B": (3, -1, ("N.E.",), (1, 8), {3: 4, 4: 10, 5: 2}),
    "C": (4, 0, ("N..S..", ".WN.NE", ".SE.WS"),
          (5, 36), {4: 50, 5: 22}),
}


def has_tower(plan, v):
    _, left, rows, _, _ = plan
    x, y, direction = v
    q, j = divmod(-y, len(rows))
    return rows[j][(x + left * q) % len(rows[0])] == direction


def totals(plan):
    _, _, rows, _, _ = plan
    return [[tuple(sum(s for v, s in ball((x, -j, d)).items() if has_tower(plan, v))
                   for d in DIRECTIONS) for x in range(len(row))]
            for j, row in enumerate(rows)]


def constructions():
    for name, plan in PLANS.items():
        r, left, rows, target, hist = plan
        m, h = len(rows[0]), len(rows)
        require(all(len(row) == m and set(row) <= set(".NESW") for row in rows), name)
        count = sum(c != "." for row in rows for c in row)
        density = Fraction(count, 4 * m * h)
        require(density == Fraction(*target), name + " density")
        table = totals(plan)
        observed = Counter(v for row in table for cell in row for v in cell)
        require(min(observed) >= r and observed == hist, name + " reception")
        require(sum(k * v for k, v in observed.items()) == 31 * count, name + " mass")
        print(f"{name:>3}  r={r}  {count}/{4*m*h} = {density}  min={min(observed)}"
              f"  signals={dict(sorted(observed.items()))}")
    for old, new in zip(("25a", "25b", "25c"), "ABC"):
        require(Fraction(*PLANS[new][3]) < Fraction(*PLANS[old][3]), new + " strict")


# Index order is part of the certificate. Directions point away from each center.
POINTS = (
    (0, 0, 'N'), (0, 0, 'E'), (0, 0, 'S'), (0, 0, 'W'),
    (-1, 0, 'E'), (0, -1, 'N'), (0, 1, 'S'), (1, 0, 'W'),
    (-1, 0, 'N'), (-1, 0, 'S'), (0, -1, 'E'), (0, -1, 'W'),
    (0, 1, 'E'), (0, 1, 'W'), (1, 0, 'N'), (1, 0, 'S'),
    (-1, -1, 'N'), (-1, -1, 'E'), (-1, 0, 'W'), (-1, 1, 'E'),
    (-1, 1, 'S'), (0, -1, 'S'), (0, 1, 'N'), (1, -1, 'N'),
    (1, -1, 'W'), (1, 0, 'E'), (1, 1, 'S'), (1, 1, 'W'),
)

# A pattern is listed once per D4 orbit around (0,0).
# Each distinct image gets the stated weight, even for nontrivial stabilizers.
WEIGHTS = {
    (0,): 26, (4,): 18, (8,): 13, (18,): 2,
    (0, 1): -5, (16, 17): 5, (0, 4): -4, (0, 12): -3,
    (4, 16): 1, (8, 19): 2, (16, 18): 4, (0, 8): -2,
    (4, 17): 2, (0, 9): -3, (16, 21): 3, (0, 10): 1,
    (0, 18): -2, (8, 17): 1, (4, 10): -1, (8, 22): 1,
    (0, 17): 3, (4, 21): -1, (8, 11): -2, (0, 19): 1,
    (8, 13): -2, (0, 20): 1, (4, 11): -1, (4, 7): 4,
    (16, 20): -2, (4, 14): -2, (16, 19): 2, (4, 23): 1,
    (8, 27): -1, (8, 10): -2, (18, 21): 2,
    (0, 9, 10): -4, (0, 17, 18): 4, (0, 20, 26): 4, (4, 11, 13): -4,
}


def symmetries():
    for reflected, turns in product((False, True), range(4)):
        perm = []
        for x, y, d in POINTS:
            i = DIRECTIONS.index(d)
            if reflected:
                x, i = -x, -i
            for _ in range(turns):
                x, y, i = y, -x, i + 1
            perm.append(POINTS.index((x, y, DIRECTIONS[i % 4])))
        yield perm


def expand():
    """Expand the local polynomial, then check cancellation using TRANSLATIONS only."""
    perms = list(symmetries())
    terms = {}
    coefficients = Counter()
    for pattern, w in WEIGHTS.items():
        orbit = {tuple(sorted(p[i] for i in pattern)) for p in perms}
        for term in orbit:
            mask = sum(1 << i for i in term)
            require(mask not in terms, "overlapping orbits")
            terms[mask] = w
            coords = sorted(POINTS[i] for i in term)
            a, b, _ = coords[0]
            key = tuple((x - a, y - b, d) for x, y, d in coords)
            coefficients[key] += w
    remaining = {k: v for k, v in coefficients.items() if v}
    require(remaining == {((0, 0, d),): 72 for d in DIRECTIONS}, "cancellation")
    print(f"{len(WEIGHTS)} orbits, {len(terms)} monomials. "
          "After translation: 72 per tower, no pair or triple terms.")
    return terms


def local_bound(terms):
    """Prove F >= 40 when all four center vertices receive at least four.

    At depth k the first k bits are assigned. A live term with zero mask is
    fixed; other live terms can only be zero or their own coefficient.
    The two prunes cover whole subtrees, with their sizes counted exactly.
    """
    balls = [ball((0, 0, d)) for d in DIRECTIONS]
    require(len(POINTS) == len(set(POINTS)) == 28, "index list")
    require(set(POINTS) == set().union(*balls), "incomplete support")
    n = len(POINTS)
    weights = [tuple(b.get(p, 0) for b in balls) for p in POINTS]
    tally = Counter()

    def visit(k, upper, live, ones):
        tally["nodes"] += 1
        if min(upper) < 4:
            tally["impossible"] += 1 << (n - k)
            return
        low = sum(w for mask, w in live if not mask or w < 0)
        if low >= 40:
            tally["bound"] += 1 << (n - k)
            return
        if k == n:
            raise ValueError(f"counterexample {ones:b}, F={low}, signals={upper}")
        bit = 1 << k
        visit(k + 1, tuple(a - b for a, b in zip(upper, weights[k])),
              [(mask, w) for mask, w in live if not mask & bit], ones)
        visit(k + 1, upper, [(mask & ~bit, w) for mask, w in live], ones | bit)

    visit(0, tuple(sum(b.values()) for b in balls), list(terms.items()), 0)
    require(tally["impossible"] + tally["bound"] == 1 << n, "unaccounted cases")
    print(f"F >= 40 verified. {tally['nodes']:,} nodes cover {1<<n:,} assignments "
          f"({tally['impossible']:,} pruned by signal, {tally['bound']:,} by score).")
    print("Lower density for r=4 is at least", Fraction(40, 4 * 72))


if __name__ == "__main__":
    constructions()
    local_bound(expand())
    print("PASS")
