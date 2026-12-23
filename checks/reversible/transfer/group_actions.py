"""Two obstructions to stronger transfer rules."""

from itertools import permutations, product


def nested():
    # S3. Two different left translations preserve the partition together.
    group = list(permutations(range(3)))

    def mul(a, b):
        return tuple(a[i] for i in b)

    def code(x, y):
        return mul(y, tuple(x.index(i) for i in range(3)))

    pairs = list(product(group, repeat=2))
    for a, b in pairs:
        assert len({(code(x, y), code(mul(a, x), mul(b, y))) for x, y in pairs}) == 6
    assert any(code(mul(x, a), x) != code(a, (0, 1, 2)) for x, a in pairs)


def three_records():
    # Every automorphism on the two-torsion preserves the plane of doubles.
    # Encode (x,2y,2z) by x+2y+4z.
    count = 0
    for u in (1, 3, 5, 7):
        for v, w in permutations((2, 4, 6), 2):
            matrix = [(u * (i & 1)) ^ (v * ((i >> 1) & 1)) ^ (w * (i >> 2))
                      for i in range(8)]
            assert len(set(matrix)) == 8
            assert any(matrix[i] == i for i in range(1, 8))
            count += 1
    assert count == 24
    words = list(product(range(2), range(4), range(4)))
    shear = [(x, (y + 2*x) % 4, (z + y) % 4) for x, y, z in words]
    swap = [(x, z, y) for x, y, z in words]
    assert set(words) == set(shear) == set(swap)
    assert [a for a, b, c in zip(words, shear, swap) if a == b == c] == [(0, 0, 0)]


if __name__ == '__main__':
    nested()
    three_records()
