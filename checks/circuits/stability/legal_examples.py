"""Check the binary five-input certificate.

Run with python3 checks/circuits/stability/legal_examples.py tex/circuits/stability/legal-examples.tex
Bit x of a truth table is its value at the five-bit input x.
"""
import re
import sys
from functools import cache
from itertools import combinations, permutations
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def mask(xs):
    return sum(1 << x for x in xs)


def read_rows(tex, label, n):
    data = re.findall(r"\b" + label + r"\s*&?=\s*\\\{([0-9,\s]+)\\\}", tex)
    require(len(data) == 1, label)
    xs = tuple(map(int, data[0].split(",")))
    require(len(set(xs)) == len(xs) == n and min(xs) >= 0 and max(xs) < 32, label)
    return xs


def block_conditions():
    """Masks for the four prescriptions on each unordered disjoint pair."""
    sums = [mask(x for x in range(32) if (x & b).bit_count() % 2) for b in range(32)]
    full = (1 << 32) - 1
    for i, j in combinations(range(1, 32), 2):
        if not i & j:
            for u in (sums[i], full ^ sums[i]):
                for v in (sums[j], full ^ sums[j]):
                    yield u & v


def candidates(conditions):
    """Five rows below 16 including zero and six above or equal to 16."""
    tails = [mask(xs) for xs in combinations(range(16, 32), 6)]
    # Bit i of contains[x] says that tails[i] contains x.
    contains = {x: mask(i for i, t in enumerate(tails) if (t >> x) & 1)
                for x in range(16, 32)}
    filters = []
    for e in conditions:
        if e & 1:
            continue
        good = 0
        for x in contains:
            if (e >> x) & 1:
                good |= contains[x]
        filters.append((e, good))

    for extra in combinations(range(1, 16), 4):
        head = 1 | mask(extra)
        live = (1 << len(tails)) - 1
        for e, good in filters:
            if not (head & e):
                live &= good
        while live:
            i = live.bit_length() - 1
            yield head | tails[i]
            live ^= 1 << i


def images(rows):
    """Permutations and translations retaining the zero row."""
    for order in permutations(range(5)):
        ys = [sum(((x >> j) & 1) << i for i, j in enumerate(order)) for x in rows]
        for t in ys:
            yield mask(y ^ t for y in ys)


def tree_outputs(leaves):
    if len(leaves) == 1:
        yield leaves[0]
        return
    # Choose the nonempty branch omitting the final leaf.
    for subset in range(1, 1 << (len(leaves) - 1)):
        left = tuple(v for i, v in enumerate(leaves) if (subset >> i) & 1)
        right = tuple(v for i, v in enumerate(leaves) if not ((subset >> i) & 1))
        for a in tables(left):
            for b in tables(right):
                yield from (a ^ b, a & b, a | b, a & ~b, b & ~a)


@cache
def tables(leaves):
    return set(tree_outputs(leaves))


def check_upper(winner, wires, parity):
    require(winner & 1, "output polarity")
    for j in range(5):
        require(any((winner >> x) & (winner >> (x ^ (1 << j))) & 1
                    for x in range(32)), "essential position")
    ordinary = tables(wires)
    require(len(ordinary) == 28473, "four-gate count")
    require(all(v == parity or (v ^ parity) & winner for v in ordinary),
            "four-gate counterexample")
    count = 0
    for size in range(1, 6):
        for fork_inputs in combinations(wires, size):
            rest = tuple(x for x in wires if x not in fork_inputs)
            for f in tables(fork_inputs):
                for v in tree_outputs(rest + (f, f)):
                    count += 1
                    if v != parity and not (v ^ parity) & winner:
                        raise ValueError("five-gate counterexample")
    require(count == 5621315, "five-gate count")


def check(tex):
    a, b, c, d, e = wires = tuple(mask(x for x in range(32) if (x >> j) & 1)
                                   for j in range(5))
    parity = a ^ b ^ c ^ d ^ e
    conditions = list(block_conditions())
    require(len(set(conditions)) == len(conditions) == 360, "block count")
    ten = mask(read_rows(tex, "B", 10))
    require(all(ten & p for p in conditions), "ten-row coverage")
    defect = (~a & b) ^ (c & ~e)
    require(defect & (1 << 2) and not (ten & defect), "ten-row cancellation")

    left = set(candidates(conditions))
    require(len(left) == 660, "normalized count")
    f = a ^ (c | d) ^ (e & ~b)
    g = (a ^ (b & c)) | (d & e)
    for label, answer, size in (("R_1", f, 300), ("R_2", f, 300), ("R_3", g, 60)):
        rows = read_rows(tex, label, 11)
        require(mask(rows) in left, label)
        require(answer != parity and not ((answer ^ parity) & mask(rows)), label)
        removed = left.intersection(images(rows))
        require(len(removed) == size, label)
        left -= removed
    require(not left, "unclassified suites")
    check_upper(mask(read_rows(tex, "W", 12)), wires, parity)
    print("Five inputs: 360 block conditions, 660 normalized suites, "
          "3 classes, 28473 tree tables and 5621315 final gate outputs checked.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text(encoding="utf-8"))
