"""Exact integer wheel certificate for OEIS A289827, lengths 11..300.
Requires numpy and sympy. No probabilistic primality or floating point."""
import numpy as np
from sympy import primepi

def wheel(primes):
    W=1
    for p in primes: W*=p
    a=np.ones(W,dtype=np.int8)
    for p in primes:a[::p]=0
    s=np.r_[0,np.cumsum(np.r_[a,a[:300]],dtype=np.int32)]
    return W,a,s

def verify():
    W,a,s=wheel([2,3,5,7,11,13,17])
    left=[]
    for m in range(11,301):
        if int(np.max(s[m:m+W]-s[:W]))>=int(primepi(m)): left.append(m)
    print("17-wheel unresolved:",left)
    assert left==[189,190,*range(217,227)]
    W,a,s=wheel([2,3,5,7,11,13,17,19])
    last=[]
    for m in left:
        if int(np.max(s[m:m+W]-s[:W]))>=int(primepi(m)):last.append(m)
    print("19-wheel unresolved:",last)
    assert last==list(range(219,223))
    # CRT: lift every surviving start residue r to r+jW modulo 23W.
    # An interval here starts at r (inclusive), not at r+1.
    for m in last:
        counts=s[m:m+W]-s[:W]
        r=np.flatnonzero(counts>=int(primepi(m)))
        mx=0
        for j in range(23):
            k=(-r-j*W)%23
            loss=np.zeros(len(r),dtype=np.int16)
            for i in range(0,m,23):
                off=k+i
                loss+=(off<m)*a[(r+off)%W]
            mx=max(mx,int(np.max(counts[r]-loss)))
        print("23-wheel",m,"candidate residues",len(r),"upper bound",mx)
        assert mx<int(primepi(m))
    # For n>=23 every prime in (n,n+m] is coprime to this wheel.
    # For the finitely many smaller n with m<=n, count directly.
    for n in range(11,23):
        for m in range(11,n+1):
            assert primepi(n+m)-primepi(n)<primepi(m),(n,m)
    print("All 290 lengths excluded for every n>=m.")

if __name__=="__main__":verify()
