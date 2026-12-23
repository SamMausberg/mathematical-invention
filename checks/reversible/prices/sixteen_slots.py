"""Finite certificates for the reversible examples.

The tests for one extra probe are necessary conditions, applied to every
budget and every extracted split, not an enumeration of saved symbols.
"""

def bits(a):
    while a:
        b=a & -a
        a ^= b
        yield b.bit_length()-1

def joined(left,right,d):
    m=len(left)
    A=(1<<m)-1
    D=(1<<d)-1
    return [z|(D<<m) for z in left]+[(z<<m)|(A if j<d else 0) for j,z in enumerate(right)]

def module(I,adj):
    if I==0: return True
    first=(I&-I).bit_length()-1
    out=adj[first]&~I
    return all(adj[i]&~I==out for i in bits(I))

def modules(adj):
    return {i for i in range(1<<len(adj)) if module(i,adj)}

def reducecol(v,I):
    # canonical representative modulo the all-ones column on I
    return min(v,v^I)

def necessary(I,J,adj,a,b):
    # Nonzero degree-a coefficient supported within distance b of
    # one pattern modulo complementation, for a+b <= 1.
    if b==0:
        exceptional=0
        direction=None
        for j in bits(J):
            u=reducecol(adj[j]&I,I)
            if not u: continue
            exceptional+=1
            if exceptional>2*a or (direction is not None and u!=direction):
                return False
            direction=u
        return True
    assert a==0 and b==1
    ball={0}|{reducecol(1<<i,I) for i in bits(I)}
    space={0}
    for j in bits(J):
        u=reducecol(adj[j]&I,I)
        if u not in space:
            space |= {reducecol(w^u,I) for w in space}
            if len(space)>len(ball):
                return False
    return any(all(reducecol(v^w,I) in ball for w in space) for v in ball)

def certify(adj,verbose=False):
    n=len(adj)
    m=n//2
    A=(1<<m)-1
    full=(1<<n)-1
    B=full^A
    # For each price split a fixed finishing algorithm is selected.
    bounds={}
    examined=0
    types={}
    for a,b,t in ((0,0,0),(0,0,1),(1,0,0),(0,1,0)):
        e=a+b+t
        for I in range(1,full):
            p=I.bit_count()+t+a
            q=n+e-p
            if min(p,q)<=3: continue
            for w in ([0] if not t else [1<<i for i in bits(full^I)]):
                J=full^I^w
                examined+=1
                if necessary(I,J,adj,a,b):
                    types[a,b,t]=types.get((a,b,t),0)+1
                    first=(I&B).bit_count()+e
                    second=(J&A).bit_count()+t+b
                    data=bounds.setdefault((p,q), [0,0,0])
                    data[0]=max(data[0],first)
                    data[1]=max(data[1],second)
                    data[2]+=1
    ans=max([3]+[min(u,v) for u,v,count in bounds.values()])
    if verbose:
        print('tested partitions and budgets:',examined)
        print('p q   max first   max second   surviving')
        for (p,q),(u,v,count) in sorted(bounds.items()):
            print(f'{p:2} {q:2}{u:10}{v:13}{count:12}')
        print('certified upper bound:',m+ans)
    assert examined == 713962 and sum(row[2] for row in bounds.values()) == 55
    assert types == {(0,0,0):1, (0,0,1):18, (1,0,0):18, (0,1,0):18}
    return ans

if __name__=="__main__":
    left=[108,48,17,81,206,67,57,16]
    right=[108,140,107,167,96,93,53,10]
    m=len(left)
    n=2*m
    wanted={0,(1<<n)-1,(1<<m)-1}|{1<<i for i in range(n)}
    for d in (1,4):
        adj=joined(left,right,d)
        assert all(((adj[i]>>j)&1)==((adj[j]>>i)&1) and
                   (i!=j or not ((adj[i]>>j)&1))
                   for i in range(n) for j in range(n))
        assert modules(adj)==wanted
        print('d =',d,'verified',len(wanted),'feasible cuts among',1<<n,'subsets')
    assert certify(joined(left,right,4),True)==3
