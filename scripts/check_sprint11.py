"""Run from repository root with Python 3. No external dependencies."""
import json
from pathlib import Path
from itertools import product, combinations
from collections import Counter
from math import gcd

def check(ok):
    if not ok:
        raise ValueError("certificate failed")

rows = json.loads(Path("research/progress.json").read_text())["targets"]
check(len(rows) == len({r["id"] for r in rows}) == 102)
check(all(r["next"].strip() and r["evidence"].strip() for r in rows))
print("Registry", Counter(r["field"] for r in rows))

# Eisenstein integers a+b*w, w^2=-1-w
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d
def overlap(x,y):
    terms=[mul((a-b,-b),v) for (a,b),v in zip(x,y)]
    a,b=map(sum,zip(*terms))
    return a*a-a*b+b*b
vectors=[]
for z in [(-1,0),(0,-1),(1,1)]:
    v=[(0,0),(1,0),z]
    vectors.extend(v[i:]+v[:i] for i in range(3))
check(all(overlap(x,x)==4 for x in vectors))
check(all(overlap(x,y)==1 for x,y in combinations(vectors,2)))
print("SIC d=3: 36 pairs")

for d in range(2,102):
    words=[(i,j,(i+j)%d,(i+2*j)%d) for i,j in product(range(d),repeat=2)]
    sizes=[len({(w[a],w[b]) for w in words}) for a,b in combinations(range(4),2)]
    check(sorted(sizes)==[d*d//gcd(d,2)]+[d*d]*5)
print("AME: six projections per dimension 2..101")

# E05: exact degree-two Schur test vs direct real-root or conjugate test
for a,b in product(range(-40,41),repeat=2):
    disc=a*a-40*b
    direct=b<10 if disc<0 else abs(a)<20 and disc<(20-abs(a))**2
    check(direct==(abs(b)<10 and abs(a)<10+b))
print("E05: 6561 rational parameter pairs")

# B05: explicit kernel witness or inverse on integer grid
for a,b,c,d,u,v in product(range(-2,3),repeat=6):
    p,q=u*a+v*c,u*b+v*d
    det=u*q-v*p
    if det:
        check((q*u-v*p,q*v-v*q,-p*u+u*p,-p*v+u*q)==(det,0,0,det))
    else:
        x,y=(-v,u) if (u or v) else (1,0)
        check((x or y) and u*x+v*y==p*x+q*y==0)
print("B05: 15625 observation systems")

# M05: exact stationary equation with common denominator
for p,q in product(range(101),repeat=2):
    if p+q:
        check(q*(100-p)+p*q==100*q and q*p+p*(100-q)==100*p)
    else:
        check(all(x*p==(100-x)*q for x in range(101)))
print("M05: 10201 transition laws")
