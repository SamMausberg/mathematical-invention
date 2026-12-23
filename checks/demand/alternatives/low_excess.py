"""Exact depths for every truth table on four variable bits."""
from functools import cache
from itertools import combinations

n = 4
rows = 1 << n
full = (1 << rows) - 1
parity = [sum(((s & x).bit_count() % 2) << x for x in range(rows))
          for s in range(rows)]


@cache
def depth(f, domain):
    if f in (0, domain):
        return 0
    return 1 + min(max(depth(f & a, a), depth(f & b, b))
                   for i in range(n)
                   if (a := domain & parity[1 << i]) and (b := domain ^ a))


affine = {p ^ flip for p in parity for flip in (0, full)}
selector = set()
for i in range(n):
    bit = 1 << i
    for a, b in combinations(range(rows), 2):
        if (a | b) & bit or a.bit_count() != b.bit_count():
            continue
        for u, v in ((a, b), (b, a)):
            for high in (0, full):
                for low in (0, full):
                    selector.add(((parity[u] ^ high) & parity[bit]) |
                                 ((parity[v] ^ low) & ~parity[bit]))

for f in range(full + 1):
    excess = depth(f, full) + depth(f ^ parity[-1], full) - n
    assert excess >= 0
    assert (excess == 0) == (f in affine)
    assert (excess == 1) == (f in selector)
assert (len(affine), len(selector)) == (32, 192)
print("Four bits. All 65,536 tables match both small-excess classes.")
