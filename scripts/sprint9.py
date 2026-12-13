"""Exact bounded experiments. Requires numpy, sympy."""
from math import comb
import numpy as np
from sympy import primepi

def wheel(P,L):
    W=1
    for p in P:W*=p
    a=np.ones(W,dtype=np.int8)
    for p in P:a[::p]=0
    return W,np.r_[0,np.cumsum(np.r_[a,a[:L]],dtype=np.int32)]

def wheel_test():
    W,s=wheel([2,3,5,7,11,13,17],1000)
    left=[m for m in range(301,1001) if int(np.max(s[m:m+W]-s[:W]))>=int(primepi(m))]
    W,s=wheel([2,3,5,7,11,13,17,19],1000)
    left2=[m for m in left if int(np.max(s[m:m+W]-s[:W]))>=int(primepi(m))]
    assert len(left)==670 and len(left2)==530 and min(left2)==399
    print("wheel 17 survivors",len(left),"wheel 19 survivors",len(left2),"minimum",min(left2))

def pascal_test():
    count=0;found=[]
    for n in range(401,801):
        a=[comb(n,k) for k in range(n//2+1)]
        V=set(a)
        for i,x in enumerate(a):
            for y in a[i+1:]:
                count+=1
                if 2*y-x in V and 3*y-2*x in V:found.append((n,x,y))
    assert count==18726700 and not found
    print("Pascal pairs",count,"counterexamples",found)

if __name__=="__main__":
    wheel_test()
    pascal_test()
