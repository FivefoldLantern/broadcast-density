"""Independent full enumeration. Only imports the literal data from verify.py.

Requires Python 3.9+ and NumPy. Direct shell formula instead of a graph
traversal. A subset sum transform checks all 2^28 assignments without pruning.
"""
from collections import Counter
from itertools import product
import numpy as np
from verify import PLANS, POINTS, WEIGHTS

D = "NESW"
# Contributions TO the north vertex at (0,0), grouped by strength.
NORTH = {
    4: [(0, 0, "N")],
    3: [(0, 0, "E"), (0, 0, "W"), (0, 1, "S")],
    2: [(0, 0, "S"), (1, 0, "W"), (-1, 0, "E"), (0, 1, "E"), (0, 1, "W")],
    1: [(0, -1, "N"), (1, 0, "N"), (1, 0, "S"), (-1, 0, "N"),
        (-1, 0, "S"), (0, 1, "N"), (-1, 1, "E"), (1, 1, "W")],
}
V = {"N": (0, 1), "E": (1, 0), "S": (0, -1), "W": (-1, 0)}
DIR = {v: k for k, v in V.items()}


def transform(p, ex, ey):
    def mv(x, y):
        return x*ex[0] + y*ey[0], x*ex[1] + y*ey[1]
    x, y, d = p
    return (*mv(x, y), DIR[mv(*V[d])])


def verify_data():
    # Images of the coordinate basis, in both orientations.
    frames = [(ex, ey) for ex, ey in product(V.values(), repeat=2)
              if ex[0]*ey[0] + ex[1]*ey[1] == 0]
    kernels = [{transform(p, ex, ey): w for w, pts in NORTH.items() for p in pts}
               for ex, ey in frames if ex[0]*ey[1] - ex[1]*ey[0] == 1]
    if set().union(*kernels) != set(POINTS):
        raise ValueError("support")
    for name, (r, l, rows, (a, b), expected) in PLANS.items():
        h, w = len(rows), len(rows[0])
        # Independently use residues modulo a vertical period h*w.
        towers = {((i - l*q) % w, (-j - h*q) % (h*w), d)
                  for q in range(w) for j, row in enumerate(rows)
                  for i, d in enumerate(row) if d in D}
        hist = Counter(sum(z for (u, v, d), z in K.items()
                           if ((x+u) % w, (y+v) % (h*w), d) in towers)
                       for x, y, K in product(range(w), range(h*w), kernels))
        if min(hist) != r or hist != {s: w*n for s, n in expected.items()}:
            raise ValueError(name + " histogram")
        if len(towers)*b != a*4*w*w*h:
            raise ValueError(name + " density")
    terms = Counter()
    for I, coef in WEIGHTS.items():
        orbit = {frozenset(transform(POINTS[i], ex, ey) for i in I)
                 for ex, ey in frames}
        for term in orbit:
            terms[term] += coef
    # Choose each possible occupied vertex as root. For each fixed set of
    # relative offsets, sum over all translated placements of the monomial.
    anchored = Counter()
    expansion = []
    for term, coef in terms.items():
        for u, v, _ in term:
            anchored[frozenset((x-u, y-v, d) for x, y, d in term)] += coef
        expansion.append((sum(2**POINTS.index(p) for p in term), coef))
    nonzero = {k: v for k, v in anchored.items() if v}
    if nonzero != {frozenset({(0, 0, d)}): 72 for d in D}:
        raise ValueError("anchored cancellation")
    print("Six patterns, direct shells and rooted cancellation verified.", flush=True)
    return kernels, expansion


def exhaustive(kernels, expansion):
    # Split into 12 fixed and 16 variable bits. Small, bounded work arrays.
    if len(POINTS) != 28 or sum(abs(c) for m, c in expansion) >= 32767:
        raise ValueError("size or overflow bound")
    n = 16
    size = 2**n
    signal = np.array([[K.get(p, 0) for K in kernels] for p in POINTS], dtype=np.int16)
    if signal.max() > 4 or signal.min() < 0:
        raise ValueError("signal range")

    def all_sums(arr):
        sums = np.zeros((2**len(arr), 4), dtype=np.int16)
        for i, row in enumerate(arr):
            sums[2**i:2**(i+1)] = sums[:2**i] + row
        return sums

    low, high = all_sums(signal[:n]), all_sums(signal[n:])
    # Cache the Boolean masks for the low bits under different deficits.
    low = low.T.copy()
    covers = {(i, d): low[i] >= d for i in range(4) for d in range(5)}
    coef = np.zeros(size, dtype=np.int16)
    good = np.empty(size, dtype=bool)
    feasible = equal = 0
    smallest = 32767
    for h, received in enumerate(high):
        coef.fill(0)
        for mask, w in expansion:
            if (mask >> n) & ~h == 0:
                coef[mask % size] += w
        # Now coef[z] is the sum of weights whose low support equals z.
        # After the transform it is the sum over all subsets of z, i.e. F.
        for i in range(n):
            pairs = coef.reshape((-1, 2, 2**i))
            pairs[:, 1, :] += pairs[:, 0, :]
        good.fill(True)
        for i, d in enumerate(received):
            good &= covers[i, max(0, 4 - int(d))]
        feasible += int(np.count_nonzero(good))
        equal += int(np.count_nonzero(good & (coef == 40)))
        smallest = min(smallest, int(np.min(coef, where=good, initial=32767)))
    print(f"Assignments={size*len(high):,}  feasible={feasible:,}  "
          f"minimum={smallest}  attaining={equal:,}")
    if smallest != 40:
        raise ValueError("local inequality")
    print("PASS")


if __name__ == "__main__":
    exhaustive(*verify_data())
