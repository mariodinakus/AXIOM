"""Exact finite checks for Sprint 13. No asymptotic or novelty claim."""
from itertools import product, permutations

def orbit(v):
    return tuple(sorted(x*x % 13 for x in v))

for a, expected in [(0, {(0,1,12),(0,3,10),(0,4,9)}),
                    (1, {(0,0,12),(1,12,12)})]:
    sphere = {v for v in product(range(13),repeat=3)
              if (a*a+sum(x*x for x in v))%13 == 0}
    line = {v for v in sphere if (a-3*v[0]-4*v[1])%13==0
            and (3*a+v[0]-4*v[2])%13==0}
    covered = {tuple(s*x%13 for s,x in zip(sign,p))
               for v in line for p in permutations(v)
               for sign in product((-1,1),repeat=3)}
    assert len(line)==13
    assert {orbit(v) for v in sphere-covered}==expected
    assert not ({orbit(v) for v in covered} & expected)
    print("mod13",a,len(sphere),len(covered),sorted(expected))

v=((11,2,10,17,14),(5,5,2,4,12),(6,7,10,10,20))
def efx(a):
    u=[[sum(v[i][g] for g,j in enumerate(a) if j==k)
        for k in range(3)] for i in range(3)]
    return all(u[i][i]>=u[i][j]-v[i][g]
               for i in range(3) for g,j in enumerate(a))
partial=[a for a in product(range(3),repeat=4) if efx(a)]
complete=[a for a in product(range(3),repeat=5) if efx(a)]
assert len(partial)==len(complete)==8
assert not any(efx(a+(j,)) for a in partial for j in range(3))
assert (0,1,0,1,2) in complete
print("EFX", len(partial),len(complete),"zero extensions")
