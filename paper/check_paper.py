"""Recompute the tables in broadcast.tex. Python 3.10+, standard library only.

No imports from the exploratory search or the two earlier checkers.
The only input file is the TeX manuscript. All arithmetic is integral.
"""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import re


def require(ok, what):
    if not ok:
        raise ValueError(what)


def rows(text, command, arity):
    pattern = "\\" + command
    for line in text.splitlines():
        if line.lstrip().startswith(pattern + "{"):
            cells = re.findall(r"\{([^{}]+)\}", line)
            require(len(cells) == arity, line)
            yield cells


DIR = "NESW"
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))


def graphs():
    """Sum the four closed-ball indicators. Retain distinct physical vertices."""
    shells = []
    for i in range(4):
        reached = {(0, 0, i)}
        table = Counter()
        for _ in range(4):
            table.update(reached)
            nxt = set(reached)
            for x, y, j in reached:
                u, v = STEP[j]
                nxt.update(((x, y, (j + 1) % 4), (x, y, (j - 1) % 4),
                            (x + u, y + v, (j + 2) % 4)))
            reached = nxt
        require(Counter(table.values()) == {1: 8, 2: 5, 3: 3, 4: 1}, "shells")
        shells.append(table)
    return shells


def patterns(tex, shells):
    seen = set()
    printed = list(rows(tex, "Reception", 5))
    require(len(printed) == 3, "reception row count")
    reception = {name: list(map(int, values)) for name, *values in printed}
    figure = tex.split(r"\foreach \x/\y/\ang in {", 1)[1].split("}", 1)[0]
    marks = [tuple(map(int, entry.split("/"))) for entry in figure.split(",")]
    need = {"A": (2, 1, 10), "B": (3, 1, 8), "C": (4, 5, 36)}
    for name, r, m, shift, word, number, denom in rows(tex, "Pattern", 7):
        r, m, shift, number, denom = map(int, (r, m, shift, number, denom))
        tile = word.split("/")
        h = len(tile)
        require(all(len(t) == m and set(t) <= set(DIR + ".") for t in tile), word)
        require(name not in seen, name)
        seen.add(name)
        count = sum(symbol != "." for symbol in word if symbol != "/")
        require(count * denom == number * (4*m*h), "density " + name)
        if name == "C":
            angles = dict(zip(DIR, (90, 0, 270, 180)))
            plotted = [(x, -j, angles[c]) for j, row in enumerate(tile)
                       for x, c in enumerate(row) if c != "."]
            require(sorted(marks) == sorted(plotted), "figure and pattern C")
        hist = Counter()
        for x, j in product(range(m), range(h)):
            for shell in shells:
                total = 0
                for (u, v, a), w in shell.items():
                    q, b = divmod(j - v, h)
                    total += w * (tile[b][(x + u + q*shift) % m] == DIR[a])
                hist[total] += 1
        require(min(hist) == r and sum(k*v for k, v in hist.items()) == count*31, name)
        require((r, number, denom) == need[name], "upper bound " + name)
        require(set(hist) <= {2, 3, 4, 5} and [hist[t] for t in range(2, 6)]
                == reception[name], "reception table " + name)
        print(name, f"{count}/{4*m*h}", dict(sorted(hist.items())))
    require(seen == set("ABC"), "missing construction")


def image(p, flip, turn):
    x, y, i = p
    if flip:
        x, i = -x, -i
    for _ in range(turn):
        x, y = y, -x
    return (x, y, (i + turn) % 4)


def certificate(tex, shells):
    points = []
    for j, x, y, d in rows(tex, "Site", 4):
        require(len(points) == int(j), "site order")
        points.append((int(x), int(y), DIR.index(d)))
    require(len(points) == 28 and set(points) == set().union(*shells), "support")
    perms = [[points.index(image(p, f, t)) for p in points]
             for f, t in product(range(2), range(4))]
    require(all(set(p[:16]) == set(range(16)) for p in perms), "core symmetry")
    terms, coeffs = {}, Counter()
    reps = list(rows(tex, "Weight", 2))
    for indices, w in reps:
        idx = tuple(int(i) for i in indices.split(","))
        require(len(idx) == len(set(idx)) and all(0 <= i < 28 for i in idx), "index")
        images = {tuple(sorted(g[i] for i in idx)) for g in perms}
        for subset in images:
            key = sum(1 << i for i in subset)
            require(key not in terms, "two representatives of one orbit")
            terms[key] = int(w)
            first, *rest = sorted(points[i] for i in subset)
            x, y, _ = first
            shape = tuple((a-x, b-y, d) for a, b, d in [first] + rest)
            coeffs[shape] += int(w)
    require((len(reps), len(terms), len(coeffs)) == (39, 262, 90), "term counts")
    require(sum(map(abs, terms.values())) == 824, "absolute coefficient sum")
    nz = {k: w for k, w in coeffs.items() if w}
    require(nz == {((0, 0, j),): 72 for j in range(4)}, "translation sum")
    print("39 orbits, 262 terms, 90 translation classes; residual:", nz)
    return points, perms, terms


def bitset(indices):
    return sum(1 << j for j in indices)


def local_check(tex, shells, points, perms, terms):
    groups = [[j for j in range(16, 28) if points[j] in shell] for shell in shells]
    require(groups == [[19, 22, 27], [23, 25, 26], [17, 21, 24], [16, 18, 20]],
            "outer groups")
    require(all(s[points[j]] == 1 for g, s in zip(groups, shells) for j in g),
            "unit contributions")
    group_masks = [bitset(g) for g in groups]
    options = []
    for g in groups:
        subsets = [bitset(i for i, take in zip(g, bits) if take)
                   for bits in product(range(2), repeat=3)]
        options.append([[m for m in subsets if m.bit_count() >= d] for d in range(4)])
    core_mask = (1 << 16) - 1
    inner = []
    same = [[] for g in groups]
    for mask, weight in terms.items():
        hits = [i for i, gm in enumerate(group_masks) if gm & mask]
        if not hits:
            inner.append((mask, weight))
        elif len(hits) == 1:
            same[hits[0]].append((mask & core_mask, mask >> 16, weight))
        else:
            require(weight >= 0, "negative term across groups")
    signal = [[(1 << j, s[p]) for j, p in enumerate(points[:16]) if p in s]
              for s in shells]
    blind_pairs = [{j for j in range(16) if points[j] not in s} for s in shells]
    require(blind_pairs == [{10, 11}, {8, 9}, {12, 13}, {14, 15}], "core visibility")
    impossible = {0}
    for pair in blind_pairs:
        impossible.add(bitset(pair))
        impossible.update(1 << j for j in pair)
    counts, table, orbits = Counter(), [], Counter()
    feasible = ties = 0
    minimum = None
    for a in range(1 << 16):
        deficits = [max(0, 4 - sum(w for bit, w in row if a & bit)) for row in signal]
        require((max(deficits) > 3) == (a in impossible), f"feasibility {a:04x}")
        if max(deficits) > 3:
            counts["infeasible"] += 1
            continue
        choices = [v[d] for v, d in zip(options, deficits)]
        ways = 1
        for d in deficits:
            ways *= sum(comb(3, k) for k in range(d, 4))
        feasible += ways
        lower = sum(w for m, w in inner if a & m == m)
        for bucket, allowed in zip(same, choices):
            active = [(tail, w) for core, tail, w in bucket if core & a == core]
            lower += min(sum(w for tail, w in active if tail & (b >> 16) == tail)
                         for b in allowed)
        kind = "above" if lower > 40 else "equal" if lower == 40 else "below"
        counts[kind] += 1
        if lower > 40:
            continue
        orbit = {bitset(g[j] for j in range(16) if a & (1 << j)) for g in perms}
        if a != min(orbit):
            continue
        orbits[kind] += 1
        # Re-evaluate the FULL polynomial for each feasible completion.
        scores = Counter()
        for blocks in product(*choices):
            assignment = a | sum(blocks)
            scores[sum(w for m, w in terms.items() if m & assignment == m)] += 1
        require(sum(scores.values()) == ways, "completion count")
        if a == 1:
            example = bitset([0, 17, 20, 23, 24])
            require(deficits == [0, 1, 2, 1] and ways == 1568, "first core")
            require(all((example & gm) in opts for gm, opts in zip(group_masks, choices))
                    and sum(w for m, w in terms.items() if m & example == m) == 40,
                    "first completion example")
        best = min(scores)
        require(best >= max(lower, 40), f"local inequality, core {a:04x}")
        minimum = best if minimum is None else min(minimum, best)
        ties += len(orbit) * scores[40]
        if lower < 40:
            table.append((f"{a:04x}", len(orbit), lower, best, scores[40]))
    printed = [(key, *map(int, entries)) for key, *entries in rows(tex, "Case", 5)]
    require(table == printed, "exception table")
    require(counts == {"above": 65345, "equal": 70, "below": 108, "infeasible": 13},
            "screening counts")
    require(orbits == {"below": 16, "equal": 11} and sum(r[1] for r in table) == 108,
            "exception orbits")
    require((feasible, minimum, ties) == (267598488, 40, 344), "local statistics")
    print("Core assignments:", dict(counts), "orbits at or below 40:", dict(orbits))
    print("Feasible assignments:", feasible, "minimum:", minimum, "minimizers:", ties)


def main():
    manuscript = Path(__file__).with_name("broadcast.tex").read_text(encoding="utf-8")
    shells = graphs()
    patterns(manuscript, shells)
    local_check(manuscript, shells, *certificate(manuscript, shells))
    print("All integer checks passed.")


if __name__ == "__main__":
    main()
