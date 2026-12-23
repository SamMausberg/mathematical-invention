"""Local finite checks for common labels. Python 3, no outside data."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from random import Random


def swap(i, j):
    return j if i == 0 else 0 if i == j else i


def explicit(k):
    # Exactly two slots per side. Digits in the order u,f,v,g in each half.
    letters = list(product(range(k), repeat=2))
    lines = {}
    components = {}
    count = 0
    for w in product(letters, repeat=4):
        (u0,f0),(u1,f1),(v0,g0),(v1,g1) = w
        I, X, Y, Z = ((u0+u1)%k, (f0+f1)%k, (v0+v1)%k, (g0+g1)%k)
        on = bool(f0 or f1)
        h0 = (I+Y+(0 if on else Z)) % k
        F,G = (h0+X)%k, (h0+Z)%k
        for j in range(4):
            key = (j,w[:j]+w[j+1:])
            old = lines.get(key,0)
            mask = 1 << (k*F+G)
            assert not old & mask
            lines[key] = old | mask
        left, right = (0,w[:2],F), (1,w[2:],G)
        components.setdefault(left,set()).add(right)
        components.setdefault(right,set()).add(left)
        for flag in [f0,f1]:
            hi = (I-Y)%k if flag else h0
            assert ((2*I-hi if flag else hi)+X)%k == F
            assert ((hi+2*Y if flag else hi)+Z)%k == G
        for blocks in [(f0,f1), (on,)]:
            answer = None
            for flag in blocks:
                differences = []
                for j in range(1,k):
                    rec = (swap(I,j)+Y)%k if flag else h0
                    assert ((I+rec-swap(I,j) if flag else rec)+X)%k == F
                    assert ((swap((rec-Y)%k,j)+Y if flag else rec)+Z)%k == G
                    if rec != h0:
                        differences.append(j)
                if differences:
                    out = 0 if len(differences)>1 else differences[0]
                    assert answer is None or out == answer
                    answer = out
            assert (answer if answer is not None else 0) == (I if on else 0)
        count += 1
    assert all(s == (1 << (k*k))-1 for s in lines.values())
    unseen = set(components)
    num = 0
    while unseen:
        todo = [unseen.pop()]
        while todo:
            children = components[todo.pop()] & unseen
            unseen -= children
            todo.extend(children)
        num += 1
    assert num == k
    print(f'K={k}, m=2: {count} words, {len(lines)} bijective lines, {num} components, switch readers and both banks')


def majority_check():
    # Test the two lists in section 7. Use a switched transposition plus
    # a raw translation that reads one more position from either side.
    rng = Random(202603)
    count = 0
    for k in [3,4,5,8]:
        size = 8*k+1
        for active in [False,True]:
            for _ in range(150):
                u,v,z = [[rng.randrange(k) for _ in range(size)] for _ in range(3)]
                f = [0]*size
                if active:
                    f[rng.randrange(size)]=1
                I,Y,Z = sum(u)%k,sum(v)%k,sum(z)%k
                t = (I+Y+(0 if active else Z))%k
                i = I if active else rng.randrange(k)
                flag = rng.randrange(size)
                j = rng.randrange(1,k)
                ta,tb = rng.randrange(size),rng.randrange(size)
                truth = ((swap(I,j)+Y if f[flag] else t) + u[ta]+v[tb])%k
                first, second = [], []
                for b in range(size):
                    flag_on = f[flag] or b==flag
                    ua = (u[ta]+(i-I if b==ta else 0))%k
                    first.append(((swap(i,j)+t-i if flag_on else t)+ua+v[tb])%k)
                    vb = (v[tb]+(t-i-Y if b==tb else 0))%k
                    second.append(((swap(i,j)+t-i if f[flag] else t)+u[ta]+vb)%k)
                assert first.count(truth)*2>size
                assert second.count(truth)*2>size
                count += 1
    print(f'Recovery: {count} seeded two-probe cases, both majorities equal the record')


def order_check():
    # Three underlying possibilities. Each coordinate j exposes all three
    # on its own certificate z_j=1, with names shifted by the next two bits.
    # When all certificates are off the rank drops to two.
    M,D = 3,6
    n = 20*M*(D+1)
    rng = Random(4136)
    trials = [[0]*n,[1]*n,[int(j==103) for j in range(n)],
              [rng.randrange(2) for _ in range(n)]]
    for word in trials:
        def shift(j, extra=-1):
            a,b=(j+1)%n,(j+2)%n
            return (int(word[a] or extra==a) + 2*int(word[b] or extra==b)) % M
        def column(j, seed, extra=-1):
            if word[j] or extra==j:
                return (seed+shift(j,extra))%M
            return int(j==0 and seed==0)
        # Measured bijections between anchor orders are cyclic shifts.
        mat = [[(shift(k,j)-shift(j,k))%M for k in range(n)] for j in range(n)]
        for p in range(n):
            fail = sum((mat[p][i]+mat[i][j]-mat[p][j])%M != 0
                       for i in range(n) for j in range(n))
            if fail <= 3*D*n:
                break
        assert fail <= 3*D*n
        out = [[] for _ in range(M)]
        for i in range(n):
            versions = Counter(tuple(column(i,(label+mat[p][a]-shift(a))%M,a)
                                     for label in range(M)) for a in range(n))
            arr,cnt = versions.most_common(1)[0]
            assert cnt >= n-5*D
            for k in range(M):
                out[k].append(arr[k])
        actual = {tuple(column(i,k) for i in range(n)) for k in range(M)}
        assert set(map(tuple,out))==actual
        print(f'Numbering: {n} disjoint certificates, {sum(word)} active, rank {len(actual)}, {fail} pivot failures, exact list')


def constants():
    count=0
    for k in range(2,101):
        M=k*k
        theta=Fr(1,M)-Fr(1,4*M*M)
        epsilon=Fr(1,8*M*k)
        for d in [0,1,2,3*M,100*M,10**8]:
            H = 2**20*k**12*(d+1)**3 if d else 1
            eta=Fr(64*d**2*(d+1),H)
            assert (1-Fr(d*(d+1),H))**2/M >= theta+Fr(1,8*M*M)
            assert eta < epsilon/(64*M**4)
            assert theta>2*eta and theta>1/Fr(M+1) and theta>k*epsilon
            count+=1
    print(f'Probability margins: {count} parameter pairs checked exactly')


if __name__ == '__main__':
    explicit(3)
    explicit(4)
    majority_check()
    order_check()
    constants()
