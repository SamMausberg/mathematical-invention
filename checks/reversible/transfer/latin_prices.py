"""Test one exchange on four slots by exhaustive adaptive decision trees.

Slots 0 and 3 contribute only x0 and y3 respectively. Fixing the unused
components gives a restriction, and any reader of the restriction works
on the original product by ignoring them. Slots 1 and 2 are read whole.
Record at {0,1} combines x0+x1 and y2+y3 in a Latin square.
Record at {0,2} combines x0+x2 and y1+y3 in a second Latin square.
"""
from collections import Counter
from itertools import permutations, product


def latin_squares(k):
    # Quotient only by output renaming, using the first row.
    first = tuple(range(k))
    def extend(rows):
        if len(rows) == k:
            yield sum(rows, ())
            return
        for row in permutations(first):
            if all(row[j] != prior[j] for j in range(k) for prior in rows):
                yield from extend(rows + (row,))
    return list(extend((first,)))


def transfers(k, plus_x, plus_y):
    letters = range(k)
    squares = latin_squares(k)
    slots = [[0] * k, [0] * (k*k), [0] * (k*k), [0] * k]
    src = [0] * (k*k)
    dst = [0] * (k*k)
    for n, (u, x, y, a, b, v) in enumerate(product(letters, repeat=6)):
        bit = 1 << n
        for table, key in zip(slots, (u, k*x+y, k*a+b, v)):
            table[key] |= bit
        src[k*plus_x(u,x)+plus_y(b,v)] |= bit
        dst[k*plus_x(u,a)+plus_y(y,v)] |= bit

    def classes(parts, square):
        groups = [0]*k
        for mask, value in zip(parts, square):
            groups[value] |= mask
        return tuple(groups)

    def solves(mask, goals, options, remaining):
        if any((mask & goal) == mask for goal in goals):
            return True
        if remaining == 0:
            return False
        for i in options:
            rest = tuple(j for j in options if i != j)
            if all(solves(mask & sub, goals, rest, remaining-1)
                   for sub in slots[i] if mask & sub):
                return True
        return False

    hist = Counter()
    matches = []
    for i, h in enumerate(squares):
        sources = classes(src, h)
        for j, q in enumerate(squares):
            targets = classes(dst, q)
            depth = next(d for d in range(4) if all(
                solves(mask, targets, (0,1,2,3), d) for mask in sources))
            hist[depth] += 1
            if depth == 2:
                matches.append((i,j))
    assert all(i == j for i,j in matches)
    return len(squares), hist


if __name__ == '__main__':
    c3 = lambda x,y: (x+y)%3
    c4 = lambda x,y: (x+y)%4
    v4 = lambda x,y: x^y
    for label, k, gx, gy, easy in [
        ('C3 C3', 3, c3, c3, 2), ('C4 C4', 4, c4, c4, 2),
        ('V4 V4', 4, v4, v4, 6), ('C4 V4', 4, c4, v4, 0),
        ('V4 C4', 4, v4, c4, 0)]:
        count, hist = transfers(k, gx, gy)
        assert count == (2 if k == 3 else 24)
        assert hist == Counter({2:easy, 3:count**2 - easy})
        print(label, 'partitions per cut', count, 'cost 2', hist[2], 'cost 3', hist[3])
