"""Small finite checks of the forest identity and the second-deck classes."""
from collections import defaultdict
from itertools import permutations


def link(partition, x, y):
    a, b = sorted((partition[x], partition[y]))
    return tuple(a if j == b else j for j in partition)


def union(first, second):
    for i, j in enumerate(second):
        if i != j:
            first = link(first, i, j)
    return first


def active(p):
    return sum(p.count(j) > 1 for j in set(p))


def maximum(p):
    return active(p) + sum(p.count(j) == 1 for j in set(p)) // 2


def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n - 1):
            for j in sorted(set(p) | {n - 1}):
                yield p + (j,)


def packet_classes(n):
    parts = list(partitions(n))
    rows = {p: [active(union(p, q)) for q in parts] for p in parts}
    counts = []
    for k in range(1, n // 2 + 1):
        tests = {p: bytes(j <= k for j in row) for p, row in rows.items()}
        labels = {p: p if maximum(p) > k else None for p in parts}
        assert len(set(tests.values())) == len(set(labels.values())) == len(
            {(labels[p], tests[p]) for p in parts})
        counts.append(len(set(labels.values())))
    return counts


def decks(n):
    arcs = list(permutations(range(n), 2))
    zero = (0,) * n
    selections = [(zero, tuple(range(n)), True)]
    charges = [{zero}]
    forests = [1]
    for x, y in arcs:
        # The new masks first use this arc as an available position.
        for i in range(len(selections)):
            d, p, forest = selections[i]

            def take(vector):
                return tuple(v + (j == x) - (j == y) for j, v in enumerate(vector))

            selections.append((take(d), link(p, x, y), forest and p[x] != p[y]))
            charges.append(charges[i] | {take(v) for v in charges[i]})
            # Count forests containing this particular arc independently.
            sub = i
            count = forests[i]
            while True:
                _, q, tree = selections[sub]
                count += int(tree and q[x] != q[y])
                if sub == 0:
                    break
                sub = (sub - 1) & i
            forests.append(count)
            assert count == len(charges[-1])

    # Each possible completion has a unique cancelling target.
    opposite = defaultdict(list)
    for i, (d, p, _) in enumerate(selections):
        opposite[tuple(-x for x in d)].append((i, p))
    counts = []
    for k in range(1, n // 2 + 1):
        tests = {}
        labels = {}
        for d, p, _ in selections:
            if (d, p) in tests:
                continue
            row = tuple(i for i, q in opposite[d] if active(union(p, q)) <= k)
            label = (d, p if maximum(p) > k else None)
            assert row and labels.setdefault(row, label) == label
            tests[d, p] = row
        assert len(labels) == len(set(labels.values()))
        counts.append(len(labels))
    print(n, "names,", len(forests), "subdecks,", counts, "classes")
    return counts


if __name__ == "__main__":
    assert [decks(n) for n in range(2, 5)] == [[3], [19], [247, 201]]
    assert [packet_classes(n) for n in range(2, 7)] == [
        [1], [1], [11, 1], [47, 1], [197, 77, 1]]
