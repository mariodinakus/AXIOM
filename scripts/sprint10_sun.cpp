// g++ -O3 -march=native -std=c++17 scripts/sprint10_sun.cpp -o /tmp/sun
// /tmp/sun 1000000000
// Exact support (not multiplicities) of A335624. First mark possible
// x^2+y^2+z^2 with x+3y+4z=t^2, then OR the first 65 square shifts. For each unset bit
// check every remaining square up to n directly. No conjectural pruning.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

bool predicted_zero(int n) {
    if(!n) return false;
    while(n%16==0) n/=16;
    return n==8 || n==24 || n==40 || n==344;
}

int main(int argc,char** argv) {
    const int M=argc==2?atoi(argv[1]):10000000;
    if(M<0 || M>1000000000) return 2;
    int L=0;
    while((L+1)*(L+1)<=M) ++L;
    const int words=M/64+1;
    vector<uint64_t> triples(words),represented(words);
    long long good=0;
    for(int t=0;t*t<=8*L;t++) {
        for(int y=0;y<=L && 3*y<=t*t;y++) {
            const int a=t*t-3*y;
            const int end=min(L,a/4);
            for(int z=max(0,(a-L+3)/4);z<=end;z++) {
                const int x=a-4*z;
                const int64_t s=int64_t(x)*x+y*y+z*z;
                if(s<=M) {
                    triples[s/64]|=uint64_t(1)<<(s%64);
                    ++good;
                }
            }
        }
    }
    for(int w=0;w<=min(L,64);w++) {
        const int offset=w*w/64, shift=w*w%64;
        if(!shift) {
            for(int i=offset;i<words;i++) represented[i]|=triples[i-offset];
        } else {
            represented[offset]|=triples[0]<<shift;
            for(int i=offset+1;i<words;i++)
                represented[i]|=(triples[i-offset]<<shift) | (triples[i-offset-1]>>(64-shift));
        }
    }
    int zeros=0, mismatch=0;
    for(int n=0;n<=M;n++) {
        bool missing=!(represented[n/64]&(uint64_t(1)<<(n%64)));
        for(int w=65;missing && w*w<=n;w++) {
            const int a=n-w*w;
            if(triples[a/64]&(uint64_t(1)<<(a%64))) missing=false;
        }
        if(missing) {
            zeros++;
            if(zeros<=50) printf("zero %d\n",n);
        }
        if(missing!=predicted_zero(n)) {
            if(mismatch<20) printf("mismatch n=%d missing=%d\n",n,int(missing));
            mismatch++;
        }
    }
    printf("limit=%d triples=%lld zeros=%d mismatches=%d\n",M,good,zeros,mismatch);
    return mismatch?1:0;
}
