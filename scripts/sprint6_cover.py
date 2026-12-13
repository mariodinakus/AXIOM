from fractions import Fraction as F
from math import gcd,isqrt
from functools import lru_cache
from itertools import combinations

def sieve(limit=100000):
    c=[0,0,0]; surviving=[]; newly=[]
    for L in range(3,limit+1,2):
        ds=set()
        for d in range(1,isqrt(L)+1,2):
            if L%d==0: ds.update((d,L//d))
        ds=sorted(ds-{1})
        density=sum((F(1,d) for d in ds),F(0))
        if density<1: c[0]+=1;continue
        mandatory=[d for d in ds if density-F(1,d)<1]
        # Disjoint groups of coprime pairs/triples; each correction is
        # exact by CRT. Union bound over groups preserves validity.
        @lru_cache(None)
        def bound(ms):
            if len(ms)<2:return F(0)
            a,*rest=ms;rest=tuple(rest);v=bound(rest)
            for i,b in enumerate(rest):
                if gcd(a,b)!=1:continue
                rest2=rest[:i]+rest[i+1:]
                v=max(v,F(1,a*b)+bound(rest2))
                for j,d in enumerate(rest2):
                    if gcd(a,d)==gcd(b,d)==1:
                        v=max(v,F(1,a*b)+F(1,a*d)+F(1,b*d)-F(1,a*b*d)+bound(rest2[:j]+rest2[j+1:]))
            return v
        pair=max((F(1,a*b) for a,b in combinations(mandatory,2) if gcd(a,b)==1),default=F(0))
        if density-pair<1:c[1]+=1;continue
        correction=bound(tuple(mandatory))
        if density-correction<1:
            c[2]+=1;newly.append((L,str(density),mandatory,str(correction)));continue
        surviving.append(L)
    return c,surviving,newly

if __name__=='__main__':
    c,s,n=sieve()
    print(c,len(s),s,n)
