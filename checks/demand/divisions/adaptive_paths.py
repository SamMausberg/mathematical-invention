"""Finite checks for adaptive divisions. Uses only the Python 3 standard library."""
from itertools import combinations, product
from functools import lru_cache
from math import comb, isqrt, log2
from random import Random


def gray_checks():
    adjacencies = 0
    for s in range(2, 11):
        M = (1 << s) - 1
        gray = [j ^ (j >> 1) for j in range(M + 1)]
        inverse = {v: j for j, v in enumerate(gray)}
        def other(v, mode):
            if mode == 0:
                return v
            if mode == 1:
                return v ^ 1
            lower_one = v & -v
            if not lower_one or lower_one == 1 << (s-1):
                return v
            return v ^ (lower_one << 1)
        def split(j):
            return ((1 << j)-1) << M | (((1 << M)-1) ^ ((1 << j)-1))
        data = (1 << (2*M))-1
        for j, v in enumerate(gray):
            for mode in range(3):
                v2 = other(v, mode)
                j2 = inverse[v2]
                assert other(v2, mode) == v and abs(j2-j) <= 1
                assert (v ^ v2).bit_count() == int(j2 != j)
                second = data ^ (split(j) & split(j2))
                assert (second | split(j)) == data
                assert second.bit_count() + s - (j2 != j) + 1 == M + s + 1
                assert (second & split(j)).bit_count() + s - (j2 != j) == s
            if j < M:
                assert inverse[other(v, 1+j%2)] == j+1
                adjacencies += 1
        assert (split(0) ^ split(M)).bit_count() == 2*M
    print(f"Gray paths: s=2..10, {adjacencies} successive pairs, exact overlaps and coverage")


def range_checks():
    # n=4, x,y,z,u in increasing bit order. Pair of parity bits packed as 0..3.
    def point(w):
        u,v = w[0]^w[1], w[2]^w[3]
        first = not (u & 8) and not ((u^v) & 4)
        pair = (u if first else v) & 3
        symbols = []
        for table in range(4):
            guess = 3*((table >> (w[0] & 1)) & 1)
            saved = int(not (first or (u & 8 and v & 3 == guess)))
            symbols.append(saved)
            prediction = (v & 3) if saved else (guess if u & 8 else u & 3)
            assert prediction == pair
        return pair, symbols
    seen = {}
    for w in product(range(16), repeat=4):
        pair,_ = point(w)
        for j in range(4):
            key = (j, w[:j]+w[j+1:])
            seen[key] = seen.get(key,0) | (1 << pair)
    assert set(seen.values()) == {15}
    stars = 0
    for a,b in combinations(range(4),2):
        t = 0 if (a^b) & 1 else 1
        center = (t|8,t,3,0)
        for j in range(-1,4):
            w = list(center)
            if j >= 0:
                w[j] ^= 8 if j < 2 else 3
            pair, syms = point(w)
            assert pair == (3 if j == -1 else 0)
            assert syms[a] * syms[b] == 0
        stars += 1
    print(f"Full range: {len(seen)} lines, all four records on 16^4 words, {stars} conflicting pairs")


@lru_cache(None)
def depth(bits, t):
    if t == 0 or t == (1 << (1 << bits)) - 1:
        return 0
    return 1 + min(max(depth(bits-1,restrict(bits,t,j,k)) for k in range(2)) for j in range(bits))


def restrict(bits,t,j,k):
    return sum(((t>>i)&1)<<z for z,i in enumerate(i for i in range(1 << bits) if (i>>j)&1 == k))


def table_checks():
    best = 0
    for t in range(65536):
        r = max(depth(2,(t >> (4*j)) & 15) for j in range(4))
        u = max(depth(2,sum(((t >> (i+4*j)) & 1) << j for j in range(4))) for i in range(4))
        d = depth(4,t)
        assert d <= (r+u)*(2*r*u+r+u)
        if r == u == 1:
            best = max(best,d)
    assert best == 3
    print(f"Sections: 65536 Boolean tables on 2+2 bits, maximum depth at (1,1) is {best}")


def simulation_checks():
    # More general than the numerical margins of (12). Give the simulation
    # a family of first sets and any known B ordering, and ensure every
    # position in the first s+1 shared probes is protected by the rule.
    rng = Random(39)
    trials = 0
    for s in range(1,9):
        p = 3*s+7
        universe = list(range(3*p))
        for _ in range(1500):
            centers = [set(rng.sample(universe,p)) for _ in range(6)]
            ref = rng.choice(centers)
            A = list((ref - set(rng.sample(sorted(ref),s))) |
                     set(rng.sample(sorted(set(universe)-ref),s)))
            rng.shuffle(A)
            B = rng.sample(universe,2*p+s)
            firsts = {t: set([j for j in B if j in C][:2*s+1]) for t,C in enumerate(centers)}
            true = set()
            prefix = set()
            for j in A:
                cand = [t for t,C in enumerate(centers) if len(prefix-C) <= s]
                assert cand
                if j in B and any(j not in centers[t] or j in firsts[t] for t in cand):
                    true.add(j)
                prefix.add(j)
            assert set([j for j in B if j in prefix][:s+1]) <= true
            assert len(true) <= len(centers)*(3*s+2)
            trials += 1
    print(f"Ordered second paths: {trials} seeded checks of candidate retention and protected overlaps")


def middle_checks():
    for s in range(1, 201):
        n = 4**(100*s) + 1
        q = isqrt(n)//3 - 1
        p = n+s-q
        N = 4**s
        M, J, b = 4*N, (3*s+2)*N, 4*s*N
        assert q > 10*(M+J+b+1)
        assert p + 2*(N+2*b+J+s+1+M) <= n-1
        assert 4*(2*(s+2*b))**3 + 2*(N+1) < q
        assert 16*N*(4*(s+2*b))**4 + 2*(N+1) < q
    for n in (1001, 10001, 100001):
        a = (4*log2(n)).__ceil__() | 1
        m = (n-1)//2
        l = n-a
        assert 2**a >= n**4 and l % 2 == 0
        denominator = comb(l,l//2)
        for t in range(m-a,m+1):
            j = (t-isqrt(l)-int(isqrt(l)**2 != l))//2
            assert t+l//2-2*j >= m+isqrt(n)//3
            # probability > 1/n^3 implies the union bound with n^4 trials
            assert n**3*comb(t,j)*comb(l-t,l//2-j) > denominator
    print("Middle upper bound: exact intersection counts for every data size at n=1001, 10001, 100001")


if __name__ == '__main__':
    gray_checks()
    range_checks()
    table_checks()
    simulation_checks()
    middle_checks()
