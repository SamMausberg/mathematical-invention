"""Check the four rational inequalities in the cube section.

Run with python3 checks/probability/percolation/hypercube_connectivity.py tex/probability/percolation/hypercube-connectivity.tex
The only numerical input is the table printed in the proof.
"""
import re
import sys
from fractions import Fraction as F
from itertools import permutations
from math import gcd, lcm
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Opposite vertices have the same index, with a shift of four on the right.
edges = [(i, j + 4) for i in range(4) for j in range(4) if i != j]
masks = range(1 << len(edges))
stars = [sum(1 << k for k, e in enumerate(edges) if i in e) for i in range(8)]
cuts = {0}
for star in stars:
    cuts |= {m ^ star for m in cuts}


def images(mask):
    pairs = [(i, j - 4) for k, (i, j) in enumerate(edges) if mask >> k & 1]
    for p in permutations(range(4)):
        for turn in (False, True):
            yield sum(1 << edges.index((p[j], p[i] + 4) if turn else (p[i], p[j] + 4))
                      for i, j in pairs)


def delete_isolated(mask):
    for k, (i, j) in enumerate(edges):
        if (stars[i] | stars[j]) & mask == 1 << k:
            return mask ^ (1 << k)
    return None


# Every entry counts group elements, including stabilizer multiplicities.
def column(mask):
    values = [0] * len(masks)
    for z in images(mask):
        values[z] += 1
    for k in range(len(edges)):
        bit = 1 << k
        for z in masks:
            if z & bit:
                values[z] += values[z ^ bit]
    return values


rows = sorted({min(images(m)) for m in masks})
cols = [m for m in rows if delete_isolated(m) is not None]
require((len(cuts), len(rows), len(cols)) == (128, 144, 43), "cube counts")
count = {m: column(m) for m in set(cols) | {3, 29, 75, 228}
         | {delete_isolated(i) for i in cols if i != 1}}
loss = [s.bit_count() - 3 * any(z and z & s == z for z in cuts) for s in masks]


def product(*factors):
    ans = [1]
    for terms in factors:
        out = [0] * (len(ans) + len(terms) - 1)
        for i, a in enumerate(ans):
            for j, b in enumerate(terms):
                out[i + j] += a * b
        ans = out
    return ans


def coefficients(t):
    # q=2z/h.  Here r0=h*r, e0=h*e, b0=h^2*e*B and s0=h*sigma.
    h = [1, 7]
    r0 = [1, 3]
    e0 = [F(1, 2), 2*t - F(1, 2)]
    s0 = [F(15, 16), F(105, 16) - F(26, 5)]
    b0 = [F(45, 8), F(315, 4) - 24 + 3*t/2, F(2205, 8) - 150 + 21*t/2]
    base = product(r0, h, h)
    ell = product(base, h, h, e0)
    bad = product([-1], base, h, e0, s0)
    u = product([F(-3, 4)], ell)
    j = product(base, h, b0)
    wedge = product([0, -2*t], base,
                    [a - F(3, 4)*b for a, b in zip(b0, product(h, e0))])
    # Multiply by 40 throughout to clear denominators.
    vals = [[40*x for x in row] for row in zip(product([48], ell), product([48], bad), u, j, wedge, strict=True)]
    require(len(vals) == 7 and all(x.denominator == 1 for r in vals for x in r),
            "polynomial scaling")
    return [tuple(map(int, row)) for row in vals]


def solve(system):
    """Integer row elimination followed by rational back substitution."""
    n = len(system)
    require(all(len(r) == n + 1 for r in system), "nonsquare basis")
    for j in range(n):
        pivot = next(i for i in range(j, n) if system[i][j])
        system[j], system[pivot] = system[pivot], system[j]
        top = system[j]
        for i in range(j+1, n):
            row = system[i]
            if row[j]:
                tail = [top[j]*a - row[j]*b for a, b in zip(row[j+1:], top[j+1:])]
                d = gcd(*tail) or 1
                row[j:] = [0] + [x//d for x in tail]
    x = [F(0)] * n
    for i in reversed(range(n)):
        row = system[i]
        x[i] = (F(row[-1]) - sum(row[j]*x[j] for j in range(i+1, n))) / row[i]
    return x


def selected(index, bits):
    require(bits < 1 << len(index), "invalid selection")
    return (m for i, m in enumerate(index) if bits >> i & 1)


def verify(table, orbit, side, t):
    weights = coefficients(t)
    active = []
    tight = []
    for k in range(7):
        c, r = table[orbit, k][2*side:2*side+2]
        active.extend((k, m) for m in selected(cols, c))
        tight.extend((k, s) for s in selected(rows, r))
    require(all(k < 6 for k, _ in active), "excess degree")

    def target(k, s):
        a, b, c, d, f = weights[k]
        return (a*loss[s] + b*(s not in cuts) + c*count[29][s]
                + d*count[orbit][s] + f*count[3][s])

    def entry(k, s, i, m):
        if k == i:
            return count[m][s]
        if k == i + 1:
            return 7*count[m][s] - (0 if m == 1 else 2*count[delete_isolated(m)][s])
        return 0

    x = solve([[entry(k, s, i, m) for i, m in active] + [target(k, s)]
               for k, s in tight])
    scale = lcm(*(a.denominator for a in x))
    residual = [[scale*target(k, s) for s in masks] for k in range(7)]
    for (i, m), a in zip(active, x, strict=True):
        for k in (i, i+1):
            factor = int(scale*a)
            for s in masks:
                residual[k][s] -= factor*entry(k, s, i, m)
    for k, row in enumerate(residual):
        for s, val in enumerate(row):
            require(val >= 0 and (s not in cuts or val == 0), (orbit, t, k, s, val))
    print(f"Orbit {orbit}, T/q = {t}: {len(active)} pivots, 4096 masks checked.")


def main(path):
    table = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if re.fullmatch(r" *(228|75) [0-6]( [0-9a-f]{11} [0-9a-f]{36}){2}", line):
            j, k, *words = line.split()
            key = int(j), int(k)
            require(key not in table, "duplicate line")
            table[key] = [int(word, 16) for word in words]
    require(len(table) == 14, "missing certificate data")
    for j in (228, 75):
        verify(table, j, 0, F(1, 2))
        verify(table, j, 1, F(5, 3))


if __name__ == "__main__":
    main(sys.argv[1])
