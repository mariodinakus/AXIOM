"""Exact rational reproduction; not a new lower bound versus literature."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import combinations
from functools import lru_cache

def sieve(limit=100000):
    c=[0,0,0,0,0]; surviving=[]; newly=[]
    for L in range(3,limit+1,2):
        ds=set()
        for d in range(1,isqrt(L)+1,2):
            if L%d==0: ds.update((d,L//d))
        ds=sorted(ds-{1})
        density=sum((F(1,d) for d in ds),F(0))
        if density<1: c[0]+=1;continue
        mandatory=[d for d in ds if density-F(1,d)<1]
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
        if density-bound(tuple(mandatory))<1:c[2]+=1;continue
        if 3 in mandatory and 5 in mandatory:
            upper=F(7,15)
            for d in ds:
                if d in (3,5):continue
                extra=F(1,d)
                for p in (3,5):
                    if d%p:extra*=F(p-1,p)
                upper+=extra
            if upper<1:c[3]+=1;newly.append((L,str(upper)));continue
        best=density
        for k in range(1,len(mandatory)+1):
            for group in combinations(mandatory,k):
                if any(gcd(a,b)>1 for a,b in combinations(group,2)):continue
                prod=F(1)
                for a in group:prod*=1-F(1,a)
                upper=1-prod
                for d in ds:
                    if d in group:continue
                    ex=F(1,d)
                    for a in group:
                        if gcd(a,d)==1:ex*=1-F(1,a)
                    upper+=ex
                best=min(best,upper)
        if best<1:c[4]+=1;newly.append((L,str(best)));continue
        surviving.append(L)
    return c,surviving,newly

if __name__=="__main__":
    c,s,n=sieve()
    print("exclusion buckets",c,"survivors",len(s),s)
    print("newly excluded",n)
    assert c==[49789,114,52,23,1] and len(s)==20 and s[0]==10395
