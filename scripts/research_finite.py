"""Exact bounded checks, not a proof of either infinite conjecture."""
from fractions import Fraction
from math import comb

def covering_period_bound(limit=1000):
    survivors = []
    ruled_by_overlap = []
    for L in range(3, limit+1, 2):
        divisors = [d for d in range(3, L+1, 2) if L % d == 0]
        density = sum((Fraction(1,d) for d in divisors), Fraction(0))
        if density < 1:
            continue
        if L == 945:
            # All possible distinct odd moduli divide L. Omitting either
            # 3 or 5 gives density < 1; including both gives overlap 1/15.
            assert density - Fraction(1,3) < 1
            assert density - Fraction(1,5) < 1
            assert density - Fraction(1,15) < 1
            ruled_by_overlap.append(L)
        else:
            survivors.append(L)
    return survivors, ruled_by_overlap

def pascal_four(limit=100):
    found=[]
    for n in range(limit+1):
        values=sorted({comb(n,k) for k in range(n+1)})
        V=set(values)
        for i,a in enumerate(values):
            for b in values[i+1:]:
                if 2*b-a in V and 3*b-2*a in V:
                    found.append((n,a,b,2*b-a,3*b-2*a))
    return found

if __name__ == "__main__":
    print("Odd cover periods <=1000 not excluded, overlap exclusions:", covering_period_bound())
    print("Four-term positive-step Pascal progressions in rows 0..100:", pascal_four())
