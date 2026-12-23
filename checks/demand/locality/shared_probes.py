"""Small supplementary checks for shared probe costs using exact integers."""
from itertools import combinations, product
from functools import cache

def transform(v):
    w = list(v)
    s = 1
    while s < len(w):
        for i in range(len(w)):
            if not i & s:
                a,b = w[i], w[i+s]
                w[i], w[i+s] = a+b, a-b
        s *= 2
    return w

def rank_mod(rows, prime=1009):
    pivots = {}
    for v in rows:
        v = list(v)
        for i in range(len(v)):
            x = v[i] % prime
            if not x:
                continue
            if i not in pivots:
                inv = pow(x,-1,prime)
                pivots[i] = [z*inv % prime for z in v]
                break
            v = [(u-x*w)%prime for u,w in zip(v,pivots[i])]
    return len(pivots)

@cache
def depth(v):
    if len(set(v))<=1:
        return 0
    return 1+min(max(depth(tuple(x for k,x in enumerate(v) if ((k>>j)&1)==a))
                     for a in range(2)) for j in range(len(v).bit_length()-1))

def check_switch():
    M=4
    rows=[]
    for i,j,step,order in product(range(M), range(M), (1,2), range(2)):
        j,k = M+j, M+((j+step)%M)
        if order: j,k = k,j
        row=tuple((1-2*((w>>j)&1)) if not (w>>i)&1 else (2*((w>>k)&1)-1)
                  for w in range(1<<(2*M)))
        assert depth(row)==2
        used={l for l in range(2*M) if any(x!=row[a^(1<<l)] for a,x in enumerate(row))}
        assert used=={i,j,k}
        rows.append(row)
    targets=[(1<<i)|(1<<j) for i in range(M) for j in range(M,M*2)]
    wanted=[[1-2*((a&w).bit_count()%2) for w in range(1<<(2*M))] for a in targets]
    assert rank_mod(rows+ wanted)==rank_mod(rows)
    spectrum=transform([sum(z) for z in zip(*rows)])
    assert all(v==(len(rows)*len(rows[0])//(M*M) if i in targets else 0)
               for i,v in enumerate(spectrum))
    print('switch: all',len(rows),'ordered draws have adaptive depth 2 and 3 relevant positions')
    print('switch: mean sign checked on 256 words, full set of',len(wanted),'parities in span modulo 1009')

def check_matrices():
    count=0
    for n in range(3,11):
        for r in range(1,4):
            for l in range(n+1):
                if 2*l+r>n: continue
                s=[sum(1<<x for x in t) for t in combinations(range(n),l)]
                t=[sum(1<<x for x in t) for t in combinations(range(n),r+l)]
                for w in (lambda x:1, lambda x: 1+(53*x+13*x*x)%79):
                    assert rank_mod(([w(b^a) if a&b==a else 0 for a in s] for b in t))==len(s)
                    count+=1
    print('top degree: full column rank for',count,'small multiplication matrices modulo 1009')

def check_mask():
    # Every full depth-two tree probing distinct binary slots among four.
    count=0
    for i,j,k in product(range(4),repeat=3):
        if i==j or i==k: continue
        leaves=[2*((x>>i)&1)+((x>>(k if (x>>i)&1 else j))&1) for x in range(16)]
        for values in product((-1,0,1),repeat=4):
            if not any(values): continue
            g=[values[b] * (-1)**x.bit_count() for x,b in enumerate(leaves)]
            d=max(i.bit_count() for i,w in enumerate(transform(g)) if w)
            assert sum(bool(v) for v in g)*2**(d-2)>=16
            count+=1
    print('mass lemma:',count,'nonempty masked, signed, adaptive trees passed')

def check_two_sided():
    # Supports of degree <= b translated by unions of groups.
    count=0
    for b in range(4):
        for m in (1,2,3):
            size=2*b+1
            base=[sum(1<<i for i in a) for l in range(b+1)
                  for a in combinations(range(size*m),l)]
            union=set()
            for d in range(1<<m):
                shift=sum(((1<<size)-1)<<(size*i) for i in range(m) if d>>i&1)
                translated={x^shift for x in base}
                assert not union & translated
                union.update(translated)
                count+=1
    print('two-sided controls:',count,'translated balls checked for mutual disjointness within parameters')

def check_kernel():
    # Degree four vanishes although all coefficients of the multiplier are positive.
    weights = {(1, 2): 16, (3, 4): 2, (5, 6): 2}
    for four in combinations(range(1, 7), 4):
        total = 0
        for i, j in combinations(four, 2):
            if i <= 2 < j:
                rest = tuple(x for x in four if x not in (i, j))
                total += (-1)**((i == 2) + (j > 4)) * weights.get(rest, 1)
        assert total == 0


if __name__=='__main__':
    check_kernel()
    check_mask()
    check_switch()
    check_matrices()
    check_two_sided()
