"""Independent finite certificates for Sprint 15. Python 3."""
from itertools import product
from collections import Counter, deque

def mat(q):
    a,b,c,d=q
    return ((a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)),
            (2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)),
            (2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d))
def mul(A,v):
    return tuple(sum(x*y for x,y in zip(row,v)) for row in A)

qs=[q for q in product(range(-2,3),repeat=4) if sum(x*x for x in q)==5]
assert len(qs)==48
mats=[mat(q) for q in qs]
for a,expected in [(0,{0:13,1:120,2:36}),(1,{0:13,1:130,2:39})]:
    sphere={v for v in product(range(13),repeat=3) if (a*a+sum(x*x for x in v))%13==0}
    good={v for v in sphere if (a-3*v[0]-4*v[1])%13==0 and (3*a+v[0]-4*v[2])%13==0}
    dist={v:0 for v in good}
    queue=deque(good)
    while queue:
        v=queue.popleft()
        for A in mats:
            w=tuple(8*x%13 for x in mul(A,v)) # 8 is inverse of 5 mod 13
            if w not in dist:
                dist[w]=dist[v]+1
                queue.append(w)
    assert set(dist)==sphere and Counter(dist.values())==expected
    print("norm5 modular BFS",a,sorted(Counter(dist.values()).items()))

tot,hit=Counter(),Counter()
for v in product(range(5),repeat=3):
    n=sum(x*x for x in v)%5
    ok=any(all(x%5==0 for x in mul(A,v)) for A in mats)
    pair=any((v[i]**2+v[j]**2)%5==0 for i,j in [(0,1),(0,2),(1,2)])
    assert ok==pair==(n in (0,1,4))
    tot[n]+=1
    hit[n]+=ok
assert [tot[i] for i in range(5)]==[25,30,20,20,30]
assert [hit[i] for i in range(5)]==[25,30,0,0,30]
print("mod5 integrality",sorted(tot.items()),sorted(hit.items()))

v=((25,30,23,16,21,28,25),(7,13,29,29,9,14,7),(23,19,27,27,30,11,18))
def efx(a):
    u=[[sum(v[i][g] for g,j in enumerate(a) if j==k)
        for k in range(3)] for i in range(3)]
    return all(u[i][i]>=u[i][j]-v[i][g]
               for i in range(3) for g,j in enumerate(a))
partial=[a for a in product(range(3),repeat=6) if efx(a)]
complete=[a for a in product(range(3),repeat=7) if efx(a)]
p=(1,2,1,0,0,2)
w=(2,1,1,2,0,0,0)
def moves(a,b):
    return sum(x!=y for x,y in zip(a,b))
assert len(partial)==59 and len(complete)==55
assert p in partial and w in complete
assert min(moves(p,b) for b in complete)==moves(p,w)==4
print("EFX",len(partial),len(complete),"sharp recourse 4 from",p)
