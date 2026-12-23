"""Check the nineteen-position tree by exact sets of reachable pairs.

Each pair records true parity and transmitted symbol. Disjoint children
allow the Cartesian product even after a change to a descendant table.
"""

from functools import cache
from itertools import permutations, product

COLORS = (0, 1, 2, 4, 8)
PROJECTION = (0, 1, 2, 3, 3, 2, 1, 0, 4, 5, 6, 7, 7, 6, 5, 4)
EXACT = {"A6": {0, 1, 2, 3, 4}, "A": {0}, "B": {0, 7}, "S": {3, 4}}
CHOICE = {"A": {0: 0}, "B": {0: 0, 7: 12}, "S": {3: 4, 4: 8}}
CHILDREN = {"root": ("V", "S"), "V": ("A", "B"), "A": ("A6", "input")}
for six in ("A6", "B", "S"):
    CHILDREN[six] = (six + "l", six + "r")
    for triple in CHILDREN[six]:
        CHILDREN[triple] = (triple + "p", "input")
        CHILDREN[triple + "p"] = ("input", "input")


def coset(x, direction):
    return tuple(sorted((x, x ^ direction)))


def send(node, x, y):
    sums = {a ^ b for a, b in product(x, y)}
    z = min(sums)
    if node == "root":
        legal = sums.intersection(COLORS)
        assert len(legal) <= 1
        return next(iter(legal), 0)
    if node == "V":
        symbol = coset(z, 11 if len(x) == len(y) == 1 else 7)
    elif node in EXACT and PROJECTION[z] not in EXACT[node]:
        symbol = coset(z, 7)
    else:
        symbol = (z,)
    assert sums.issubset(symbol)
    return symbol


@cache
def original(node):
    if node == "input":
        return {(a, (a,)) for a in COLORS}
    return join(node, *map(original, CHILDREN[node]))


def join(node, left, right):
    return {(a ^ b, send(node, x, y)) for (a, x), (b, y) in product(left, right)}


def correct(states):
    return all(a == y for a, y in states if a in COLORS)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert correct(original("root"))
    parent = {c: p for p, children in CHILDREN.items() for c in children if c != "input"}
    count = 0
    for node in parent:
        symbols = {x for _, x in original(node)}
        assert len(symbols) <= 15
        for old, new in permutations(symbols, 2):
            states = {(a, new if x == old else x) for a, x in original(node)}
            child = node
            while child != "root":
                gate = parent[child]
                inputs = [states if u == child else original(u) for u in CHILDREN[gate]]
                states = join(gate, *inputs)
                child = gate
            assert not correct(states), (node, old, new)
            count += 1
    assert count == 2418

    def replaced(node):
        assert CHOICE[node].keys() == EXACT[node]
        states = set()
        for a in range(16):
            v = PROJECTION[a]
            symbol = (CHOICE[node][v],) if v in EXACT[node] else coset(a, 7)
            assert any(x == symbol and PROJECTION[b] == v for b, x in original(node))
            states.add((a, symbol))
        return states

    assert correct(join("root", join("V", replaced("A"), replaced("B")), replaced("S")))
    print(f"Nineteen positions. All {count} merges fail. Joint replacement passes.")


if __name__ == "__main__":
    main()
