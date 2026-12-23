"""Check the printed small-grid replacement counts by projection sweeps."""
from itertools import product
from math import gcd
from pathlib import Path
import re


def count(n):
    points = list(product(range(n), repeat=2))
    orders = {0, (1 << len(points)) - 1}
    # A generic normal in each chamber can be taken as the sum of
    # the two primitive boundary rays. Only strict orderings are used.
    for a, b in product(range(1-2*n, 2*n), repeat=2):
        if gcd(a, b) != 1:
            continue
        values = [a*x + b*y for x, y in points]
        if len(set(values)) != len(points):
            continue
        red = 0
        for i in sorted(range(len(points)), key=values.__getitem__):
            red |= 1 << i
            orders.add(red)

    full = (1 << len(orders)) - 1
    rows = sorted(orders)
    sides = [sum(1 << j for j, row in enumerate(rows) if (row >> i) & 1)
             for i in range(n*n)]

    def records(sign):
        table = [full]
        for mask in sides:
            literal = mask ^ sign
            table.extend([value & literal for value in table])
        return set(table)

    red, blue = records(0), records(full)
    assert len(red) == len(blue)
    buckets = {}
    for h in red:
        for q in {h & b for b in blue}:
            buckets.setdefault(q, set()).add(h)
    assert len(buckets[0]) == len(red)-1
    for q, fiber in buckets.items():
        if q:
            # The least hull allows the largest set of full extensions.
            least = max(fiber, key=int.bit_count)
            assert all((h | least) == least for h in fiber)
    corner = sum(len({bool(h & (full ^ sides[0])) for h in fiber})
                 for fiber in buckets.values())
    joint = sum(map(len, buckets.values()))
    return (n, len(red), len(buckets)-2*len(red), len(buckets),
            corner, joint, joint-len(red)+2)


source = Path("tex/geometry/replacement/exact-replacement.tex").read_text()
printed = [tuple(map(int, line.split("&")))
           for line in re.findall(r"^ *(?:\d+)(?:&\d+){6}", source, re.M)]
assert len(printed) == 4
for i, expected in enumerate(printed, 1):
    actual = count(i)
    print(actual)
    assert actual == expected
