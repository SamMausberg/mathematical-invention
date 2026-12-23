"""Small cases of selection with four values."""

from itertools import combinations, product


def planes():
    vs = range(1, 16)
    triples = {frozenset((a, b, a ^ b)) for a, b in combinations(vs, 2)}
    assert len(triples) == 35
    for mask in range(1 << len(vs)):
        positive = {a for a in vs if mask & (1 << (a - 1))}
        scores = {p: len(p & positive) for p in triples}
        best = max(scores.values())
        winners = [p for p in triples if scores[p] == best]
        if len(positive) < 2:
            continue
        assert all(len(p & positive) >= 2 for p in winners)
        if len(winners) > 1:
            common = frozenset.intersection(*winners)
            assert common <= positive
    # Two slots with crossing planes sharing the first bit.
    def parity(a, x):
        return (a & x).bit_count() % 2
    for a in range(1, 8):
        cells = {}
        for x, y in product(range(8), repeat=2):
            record = ((x ^ y) & 1, parity(2, x) ^ parity(4, y))
            cells.setdefault(record, []).append((x, y, parity(a, x ^ y)))
        costs = []
        for rows in cells.values():
            if len({v for _, _, v in rows}) == 1:
                costs.append(0)
            elif any(len({(r[i], r[2]) for r in rows}) == len({r[i] for r in rows})
                     for i in (0, 1)):
                costs.append(1)
            else:
                costs.append(2)
        assert 2 - max(costs) == int(a in (1, 2, 3)) + int(a in (1, 4, 5))


if __name__ == "__main__":
    planes()
    print("Plane intersection and mixed records verified.")
