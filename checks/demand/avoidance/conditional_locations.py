"""Check each label and each fiber price in the binary switching construction."""
from itertools import product

a, b, u, c, v = (1 << i for i in range(5))
d, e = a ^ b, a ^ c
U = [u, u ^ d, u ^ a, u ^ b]
V = [v, v ^ e, v ^ a, v ^ c]
D = [b, d, *U, c, e, *V]
pi = [0, 3, 2, 1]


def table(b, c, U, V, ixs):
    d, e = a ^ b, a ^ c
    out = [(V[0], a, e)] * 4
    for i in ixs:
        y = U[i] ^ V[pi[i]]
        z = y ^ d
        x = U[i] ^ [y, z, 0, y ^ z][i]
        out.append((x, y, z))
    return out + [(U[0] ^ b ^ c, b ^ c, e)] * 3 + [(U[2], b ^ c, e)] * 3


def image(t, j):
    return (t[0] if j & 1 else 0) ^ (t[1] if j & 2 else 0) ^ (t[2] if j & 4 else 0)


def prices(A):
    assert all(len({image(t, j) for j in range(8)}) == 8 for t in A)
    return [max(sum(image(t, j) == f for t in A) for j in range(8)) for f in D]


A, B = table(b, c, U, V, range(4)), table(c, b, V, U, pi)
assert prices(A) == [0, 10, 5, 5, 5, 5, 4, 10, 5, 5, 5, 5]
assert prices(B) == prices(A)[6:] + prices(A)[:6]
for l, h, r in product(range(3), range(3), range(14)):
    X = A + [(u ^ a, a, b)] * l + [(v, a, e)] * h + [(u ^ a, a, u ^ a ^ v ^ e)] * r
    Y = B + [(u, a, d)] * l + [(v ^ a, a, c)] * h + [(u, a, u ^ v ^ e)] * r
    assert all(x[1] == y[1] for x, y in zip(X, Y, strict=True))
    s = list(map(min, prices(X), prices(Y)))
    assert (s[0], s[6]) == (l, h)
    assert 12 * len(X) - sum(s) == 108 + 6 * (l + h) + 8 * r
print("Both tables, selector, conditional prices and 126 extensions verified.")
