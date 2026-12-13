"""Exact integer/rational experiments; not proofs of infinite conjectures.
Run with Python and sympy installed. All bounds are inclusive."""
from fractions import Fraction
from math import gcd, isqrt, comb
from sympy import primerange

def odd_cover_sieve(limit=100000):
    density_excluded=[]; overlap_excluded=[]; survivors=[]
    for L in range(3,limit+1,2):
        ds=set()
        for d in range(1,isqrt(L)+1,2):
            if L%d==0: ds.update((d,L//d))
        ds=sorted(ds-{1})
        density=sum((Fraction(1,d) for d in ds),Fraction(0))
        if density<1: density_excluded.append(L); continue
        mandatory=[d for d in ds if density-Fraction(1,d)<1]
        overlap=max((Fraction(1,a*b) for i,a in enumerate(mandatory)
                     for b in mandatory[i+1:] if gcd(a,b)==1),default=Fraction(0))
        if density-overlap<1: overlap_excluded.append(L)
        else: survivors.append(L)
    return density_excluded,overlap_excluded,survivors

def pascal_ap4(lo=101,hi=400):
    found=[]
    for n in range(lo,hi+1):
        values=sorted({comb(n,k) for k in range(n+1)})
        V=set(values)
        for i,a in enumerate(values):
            for b in values[i+1:]:
                if 2*b-a in V and 3*b-2*a in V:
                    found.append((n,a,b,2*b-a,3*b-2*a))
    return found

def prime_residue_collisions(limit=20000):
    primes=list(primerange(1,250000))[:limit]
    assert len(primes)==limit
    S=0; seen={}; collisions=[]
    for n,p in enumerate(primes,1):
        S+=p
        a=sum(S%q for q in primes[:n])
        if a in seen: collisions.append((seen[a],n,a))
        else: seen[a]=n
    return collisions

if __name__=="__main__":
    d,c,s=odd_cover_sieve()
    print("density exclusions",len(d),"overlap exclusions",len(c),"survivors",len(s),s)
    print("Pascal rows 101–400",pascal_ap4())
    print("A343812 terms 1–20000",prime_residue_collisions())
