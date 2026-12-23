"""Finite checks using full tables of reversible answers, no third-party packages."""

from itertools import combinations, permutations, product


def submasks(mask):
    x = mask
    while True:
        yield x
        if x == 0:
            break
        x = (x - 1) & mask


def slots(n):
    return [1 << i for i in range(n)]


def table(n, phi):
    # Input represented by two bit planes.
    return {
        (u, v): (u.bit_count() & 1) + 2 * ((v.bit_count() ^ phi(u)) & 1)
        for u in range(1 << n)
        for v in range(1 << n)
    }


def polynomial(edges):
    return lambda u: sum((u & e) == e for e in edges)


def blocks(n, tab):
    full = (1 << n) - 1

    def valid(S):
        for u, v in product(submasks(full ^ S), repeat=2):
            renaming = {}
            for i, j in product(submasks(S), repeat=2):
                label = tab[i, j]
                out = tab[i | u, j | v]
                if renaming.setdefault(label, out) != out:
                    return False
        return True

    return frozenset(s for s in range(full + 1) if valid(s))


def validate(n, F, G):
    full = (1 << n) - 1
    cuts = F & {s ^ full for s in G}
    pair_ok = F & G

    def clique(T):
        return all(
            (i | j) in pair_ok
            for i, j in combinations([b for b in slots(n) if b & T], 2)
        )

    T = max((s for s in submasks(full) if clique(s)), key=int.bit_count)
    if T.bit_count() < 3:
        return False
    E = T ^ full
    good = {b & E for b in cuts if (b & T) not in (0, T)}
    if not good:
        return False
    # Solve for membership pins and equalities from the traces themselves.
    members = [i for i in slots(n) if E & i]
    eq = [
        (i, j)
        for i, j in combinations(members, 2)
        if all(bool(s & i) == bool(s & j) for s in good)
    ]
    pins = [
        (i, int(bool(i & next(iter(good)))))
        for i in members
        if len({bool(s & i) for s in good}) == 1
    ]
    predicted = {
        s
        for s in submasks(E)
        if all(bool(s & i) == bool(s & j) for i, j in eq)
        and all(bool(s & i) == b for i, b in pins)
    }
    assert predicted == good
    assert {p | t for p in good for t in submasks(T)} <= cuts
    a = len(good).bit_length() - 1
    assert len(good) == 1 << a and 2 * a <= E.bit_count()
    if n > 2 * E.bit_count() + 1:
        assert n - (len(cuts).bit_length() - 1) == E.bit_count() - a
    return True


def graph_tests():
    n = 4
    edges = [i | j for i, j in combinations(slots(n), 2)]
    families = []
    for bits in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if bits >> i & 1]
        F = blocks(n, table(n, polynomial(graph)))
        for a, b in combinations(F, 2):
            if (a & b) and (a & ~b) and (b & ~a):
                assert {a & b, a | b, a & ~b, b & ~a} <= F
        families.append(F)
    trials = sum(validate(n, F, G) for F, G in product(families, repeat=2))
    print(
        "four positions, graph pairs",
        len(families) ** 2,
        "nonempty large-clique tests",
        trials,
    )
    # Arbitrary functions on low bits, reduced modulo affine terms.
    high = [s for s in range(16) if s.bit_count() >= 2]
    n = 4
    types = set()
    for bits in range(1 << len(high)):
        poly = [e for i, e in enumerate(high) if bits >> i & 1]
        F = blocks(n, table(n, polynomial(poly)))
        types.add(F)
        for a, b in combinations(F, 2):
            if (a & b) and (a & ~b) and (b & ~a):
                assert {a & b, a | b, a & ~b, b & ~a} <= F
    print(
        "four positions, low-bit polynomials",
        1 << len(high),
        "block families",
        len(types),
    )
    print(
        "eligible family pairs",
        sum(validate(n, F, G) for F, G in product(types, repeat=2)),
    )
    # Multiple disjoint pairs, with unpaired core.
    for n in [5, 6, 7]:
        for b in range(1, (n - 3) // 2 + 1):
            edges = [3 << (2 * i) for i in range(b)]
            F = blocks(n, table(n, polynomial(edges)))
            assert len(F) == 2 ** (n - b) + 2 * b
            assert validate(n, F, set(range(1 << n)))
            print("pair construction", n, b, len(F))


def normalized_pair(tab, i, j, base=(0, 0)):
    u, v = base
    assert not ((u | v) & (i | j))
    pairs = {}
    for a, b, c, d in product([0, 1], repeat=4):
        x = tab[u + a * i, v + b * i]
        y = tab[u + c * j, v + d * j]
        pairs[x, y] = tab[u + a * i + c * j, v + b * i + d * j]
    assert len(pairs) == 16
    return pairs


def check_switches():
    tab = table(4, lambda u: (u & 1) * sum(u & e == e for e in [6, 10, 12]))
    for h in [0, 1]:
        P = normalized_pair(tab, 2, 4, (h, 0))
        assert sum(P[i, i] == tab[h, 0] for i in range(4)) == (4 if h == 0 else 2)
    tab = table(4, lambda u: int(u & 3 == 3))
    assert normalized_pair(tab, 2, 4, (0, 0)) != normalized_pair(tab, 2, 4, (1, 0))
    assert 6 not in blocks(4, tab)
    tab = table(6, lambda u: (u >> (2 + (u & 3)) & 1) * (u.bit_count() % 2))
    for h in range(4):
        target = 1 << (h + 2)
        for i, j in combinations([4, 8, 16, 32], 2):
            P = normalized_pair(tab, i, j, (h, 0))
            assert sum(P[x, x] == tab[h, 0] for x in range(4)) == (
                2 if target in (i, j) else 4
            )
    print("group, naming and address switches passed")


def check_latin_orbits():
    # Cyclic Latin squares with arbitrary row and column permutations,
    # reduced up to renaming the output according to the first row.
    for k in (3, 4):
        letters = range(k)

        def normalize(raw, letters=letters):
            index = {raw[t]: t for t in letters}
            return tuple(index[a] for a in raw)

        laws = {
            normalize([(r[a] + c[b]) % k for a in letters for b in letters])
            for r, c in product(permutations(letters), repeat=2)
        }
        assert len(laws) == (2 if k == 3 else 18)
        for type_x, type_y in product(range(1 if k == 3 else 2), repeat=2):

            def translate(t, a, b, k=k):
                return (a + b) % k if t == 0 else a ^ b

            def orbit(law, k=k, letters=letters, type_x=type_x, type_y=type_y):
                return {
                    normalize(
                        [
                            law[k * translate(type_x, a, u) + translate(type_y, b, v)]
                            for a, b in product(letters, repeat=2)
                        ]
                    )
                    for u, v in product(letters, repeat=2)
                }

            assert all(orbit(law) < laws for law in laws)
        print(
            "Latin rows and columns",
            k,
            "output classes",
            len(laws),
            "distinct orbits available",
        )


if __name__ == "__main__":
    graph_tests()
    check_switches()
    check_latin_orbits()
