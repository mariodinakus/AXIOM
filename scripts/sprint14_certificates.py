"""Independent finite certificates for Sprint 14."""
from itertools import product, permutations
from collections import Counter

def canon(v, p):
    return tuple(sorted(min(x % p, -x % p) for x in v))

for a, expected in [(0, (169,97)),(1,(182,152)),(4,(182,152)),(13,(169,97))]:
    V = [v for v in product(range(26),repeat=3)
         if (a*a+sum(x*x for x in v))%26==0]
    good = {canon(v,26) for v in V if (a-3*v[0]-4*v[1])%13==0
            and (3*a+v[0]-4*v[2])%13==0 and a%2==v[0]%2 and v[1]%2==v[2]%2}
    counts = Counter(sum(x%2 for x in v) for v in V)
    hit = Counter()
    for v in V:
        if canon(v,26) in good:
            hit[sum(x%2 for x in v)] += 1
    for k in counts:
        mult = 1 if k in (0,3) else 3
        assert (counts[k],hit[k]) == tuple(mult*x for x in expected)
    print("mod26", a, sorted(counts.items()), sorted(hit.items()))

def line(v):
    u = pow(next(x for x in v if x),-1,13)
    return tuple(x*u%13 for x in v)
lines = {line(v) for v in product(range(13),repeat=3)
         if any(v) and sum(x*x for x in v)%13==0}
assert len(lines)==14
bad = {v for v in lines if 0 in v}
assert len(bad)==6

def mat(q):
    a,b,c,d=q
    return ((a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)),
            (2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)),
            (2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d))
def kernel(A):
    return {v for v in lines if all(sum(x*y for x,y in zip(row,v))%13==0 for row in A)}
qs = [q for q in product(range(-3,4),repeat=4) if sum(x*x for x in q)==13]
assert len(qs)==112
edges=set()
for q in qs:
    A=mat(q)
    src=kernel(A)
    dst=kernel(tuple(zip(*A)))
    assert len(src)==len(dst)==1
    u,v=next(iter(src)),next(iter(dst))
    assert (u in bad)==(v in bad)
    edges.add((u,v))
print("quaternion norm 13:", len(qs), "directed edges:", len(edges),
      "bad-to-good:", sum(u in bad and v not in bad for u,v in edges))

v=((11,2,10,17,14),(5,5,2,4,12),(6,7,10,10,20))
def efx(a):
    u=[[sum(v[i][g] for g,j in enumerate(a) if j==k)
        for k in range(3)] for i in range(3)]
    return all(u[i][i]>=u[i][j]-v[i][g] for i in range(3) for g,j in enumerate(a))
partial=[a for a in product(range(3),repeat=4) if efx(a)]
complete=[a for a in product(range(3),repeat=5) if efx(a)]
dist={a:min(sum(x!=y for x,y in zip(a,b)) for b in complete) for a in partial}
assert Counter(dist.values())=={1:7,2:1}
assert dist[(1,0,0,2)]==2
assert (0,2,0,2,1) in complete
print("EFX recourse",dist)
