"""Finite tests for the cover transitions and crossed permutation squares."""
from itertools import combinations, permutations, product


def legal(words):
    used = set()
    for i, r, f, b in words:
        if (i, r) in used:
            return False
        for j, _, g, c in words:
            if (i == j) != (f == g) or (i == j) != (b == c):
                return False
        used.add((i, r))
    return True


def records(words, mode):
    if mode == "letter":
        return {words}
    used = tuple(sorted((i, r) for i, r, _, _ in words))
    if not used:
        return {()}
    i, _, active, bit = min(words)
    if len(words) == 1:
        return {(used, active, bit if active else None)}
    if used[-1][0] != i:
        return {(used, bit)}
    if mode == "answer":
        return {(used,)}
    if mode == "first" or active:
        return {(used, bit)}
    if mode == "second":
        return {(used, 0), (used, 1)}
    assert mode == "third"
    return {(used, i if i < 2 else None)}


def check_transitions():
    letters = tuple(product(range(3), range(2), range(2), range(2)))
    words = [w for k in range(5) for w in combinations(letters, k) if legal(w)]
    for mode, count in zip(("answer", "first", "second", "third"), (76, 79, 79, 80)):
        assert len(set.union(*(records(w, mode) for w in words))) == count
    for a, b, expected in (("answer", "letter", 412), ("first", "letter", 415),
                           ("second", "first", 727), ("third", "third", 703)):
        cells = {}
        for x, y in product(words, repeat=2):
            if (b == "letter" and len(y) > 1) or not legal(x + y):
                continue
            for key in product(records(x, a), records(y, b)):
                allowed = records(x + y, a)
                cells[key] = cells.get(key, allowed) & allowed
                assert cells[key], key
        assert len(cells) == expected
    print("All legal record transitions at widths 76, 79, 80 checked.")


def check_crossings(n, classes):
    group = list(permutations(range(n)))
    size = len(group)
    # Entry (i,j) is i composed with the inverse of j.
    table = {(i, j): tuple(i[j.index(t)] for t in range(n))
             for i, j in product(group, repeat=2)}
    by_column = {(j, val): i for (i, j), val in table.items()}
    for i in group:
        hits = 0
        for j, v in product(group, repeat=2):
            u = by_column[v, table[i, j]]
            hits += table[i, u] == table[j, v]
        assert hits == size * classes
    print(f"S{n} gives {hits} double coincidences for every fixed first index.")


if __name__ == "__main__":
    check_transitions()
    for degree, count in enumerate((2, 3, 5, 7), 2):
        check_crossings(degree, count)
