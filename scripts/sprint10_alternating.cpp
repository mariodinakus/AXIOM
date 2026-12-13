// g++ -O3 -march=native -std=c++17 scripts/sprint10_alternating.cpp -o /tmp/alt
// /tmp/alt 10000000000  (about 2.5 GB RAM)
// Reproduce the two different Resta checks for OEIS A308403 (May 2019).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=vector<U>;
static bool test(const Bits& a,U k){return (a[k/64]>>(k%64)) & U(1);}

void alternating_primes(Bits& A, U M) {
    // With p_k increasing, a_k=p_k-a_{k-1} and a_{k+2}>a_k.
    // Finish only after the two parity subsequences have both passed M.
    const U top=2*M+100000000;
    vector<U> primes;
    for(U p=3;p*p<=top;p+=2){
        bool prime=true;
        for(U d:primes){
            if(d*d>p) break;
            if(p%d==0){prime=false; break;}
        }
        if(prime) primes.push_back(p);
    }
    const U block=1<<18;
    vector<unsigned char> mark(block);
    U count=1,a=2,prev=0;
    A[0]|=U(1)<<2;
    for(U lo=3; lo<=top; lo+=2*block){
        U hi=min(top,lo+2*block-2);
        fill(mark.begin(),mark.end(),1);
        for(U p:primes){
            if(p*p>hi) break;
            U j=max(p*p,(lo+p-1)/p*p);
            if(j%2==0) j+=p;
            for(;j<=hi;j+=2*p) mark[(j-lo)/2]=0;
        }
        for(U j=lo;j<=hi;j+=2) if(mark[(j-lo)/2]){
            ++count;
            prev=a;
            a=j-prev;
            if(count==2) assert(a==1);
            if(count==13) assert(a==22);
            if(count==90) assert(a==201);
            if(a<=M) A[a/64]|=U(1)<<(a%64);
            else if(prev>M){
                printf("primes=%llu last_prime=%llu terminal_pair=%llu,%llu\n",
                    (unsigned long long)count,(unsigned long long)j,
                    (unsigned long long)prev,(unsigned long long)a);
                return;
            }
        }
    }
    fprintf(stderr,"Both parity bounds were not reached.\n");
    exit(2);
}

void power_sum(const Bits& A, Bits& B, U base, U M){
    fill(B.begin(),B.end(),0);
    for(U p=1;p<=M;p*=base){
        U off=p/64,sh=p%64;
        if(!sh) {
            for(U i=off;i<B.size();i++) B[i]|=A[i-off];
        } else {
            B[off]|=A[0]<<sh;
            for(U i=off+1;i<B.size();i++)
                B[i]|=(A[i-off]<<sh) | (A[i-off-1]>>(64-sh));
        }
    }
}
int main(int argc,char** argv){
    const U M=argc==2?strtoull(argv[1],nullptr,10):10000000ULL;
    if(M<1000 || M>10000000000ULL) return 2;
    Bits A(M/64+1),B(A.size());
    alternating_primes(A,M);
    const U n=4551086841ULL;
    if(n<=M){
        int count=0;
        for(U x=1;x<n;x*=2) for(U y=1;x+y<n;y*=12) {
            assert(!test(A,n-x-y));
            count++;
        }
        printf("2,12 residuals checked at 4551086841=%d, matches=0\n",count);
    }
    power_sum(A,B,6,M);
    power_sum(B,A,3,M);
    assert((A[0]|U(7))==~U(0));
    for(U i=1;i+1<A.size();i++) assert(A[i]==~U(0));
    for(U i=64*(A.size()-1);i<=M;i++) assert(test(A,i));
    printf("6,3 all integers 3..%llu represented\n",(unsigned long long)M);
}
