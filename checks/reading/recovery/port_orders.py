"""Minimum selector-chain widths, retaining arbitrary prefixes."""

def matching(height):
    if height == 0:
        return [1, 0]
    sub = matching(height - 1)
    return ([2 * len(sub) + 1] + [1 + x for x in sub]
            + [1 + len(sub) + x for x in sub] + [0])


def first_failure(green, width):
    n = len(green)
    full = (1 << n) - 1
    neighbors = [(1 << ((i - 1) % n), 1 << ((i + 1) % n), 1 << green[i])
                 for i in range(n)]
    touch = [a | b | c for a, b, c in neighbors]
    layer = {0: (0, 0)}
    for size in range(1, n):
        following = {}
        for mask, (old, frontier) in layer.items():
            available = full ^ mask
            # A new isolated vertex would add three crossing edges.
            if (4 << (old + 3)) > width:
                available &= frontier
            while available:
                bit = available & -available
                available -= bit
                enlarged = mask | bit
                if enlarged in following:
                    continue
                a, b, c = neighbors[bit.bit_length() - 1]
                degree = old + 3 - 2 * (bool(a & mask) + bool(b & mask) + bool(c & mask))
                if 4 * ((1 << degree) + (degree < 3 * (n - size))) <= width:
                    following[enlarged] = (degree, frontier | touch[bit.bit_length() - 1])
        if not following:
            return size
        layer = following
    return None


for height, optimum, failure in [(1, 36, 1), (2, 68, 18), (3, 68, 34), (4, 132, 67)]:
    tree = matching(height)
    n = 2 * len(tree)
    easy = [i ^ 1 for i in range(n)]
    hard = tree + easy[len(tree):]
    for graph, expect, layer in [(easy, 36, 1), (hard, optimum, failure)]:
        assert all(graph[j] == i for i, j in enumerate(graph))
        widths = [32, 36, 64, 68, 128, 132]
        assert first_failure(graph, widths[widths.index(expect) - 1]) == layer
        assert first_failure(graph, expect) is None
    print(n, "vertices. Minimum widths", 36, optimum)
