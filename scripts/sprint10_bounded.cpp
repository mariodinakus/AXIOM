// g++ -O3 -std=c++17 scripts/sprint10_bounded.cpp -o /tmp/bounded && /tmp/bounded
// Three finite OEIS benchmark statements. No unbounded conclusion.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;

void four_squares() {
    constexpr int M=1000000, L=1000;
    struct Witness {short a=-1,y=0,z=0,w=0,b=0;};
    vector<Witness> proof(M+1);
    // x=a^2, -7x-8y+8z+16w=b^2 determines z.
    for(int a=0;a*a<=L;a++) {
        const int x=a*a;
        for(int b=0;b*b<=24*L;b++) {
            if((b*b+7*x)%8) continue;
            const int c=(b*b+7*x)/8;
            for(int w=0;w<=L;w++) {
                const int lo=max(0,2*w-c), hi=min(L,L+2*w-c);
                for(int y=lo;y<=hi;y++) {
                    const int z=c+y-2*w;
                    const int n=x*x+y*y+z*z+w*w;
                    if(n>M) break; // increasing in y on z>=0
                    if(proof[n].a<0) proof[n]={short(a),short(y),short(z),short(w),short(b)};
                }
            }
        }
    }
    for(int n=0;n<=M;n++) {
        const auto [a,y,z,w,b]=proof[n];
        const int x=a*a;
        assert(a>=0 && y>=0 && z>=0 && w>=0 && b>=0);
        assert(x*x+y*y+z*z+w*w==n && -7*x-8*y+8*z+16*w==b*b);
    }
    printf("A281977 rechecked %d witnesses (0..%d)\n",M+1,M);
}

void prime_pairs() {
    constexpr int M=100000;
    auto bound=[](long long n){return 1+n*(n+1)/2;};
    const long long end=bound(M);
    vector<int> ps;
    for(int p=3;1LL*p*p<=end;p+=2) {
        bool prime=true;
        for(int d:ps) {
            if(d*d>p) break;
            if(p%d==0){prime=false; break;}
        }
        if(prime) ps.push_back(p);
    }
    constexpr int block=1<<18;
    vector<unsigned char> mark(block);
    vector<int> f(M+1);
    f[1]=1;
    int total=1,next=2;
    for(long long lo=3;lo<=end;lo+=2*block) {
        const long long hi=min(end,lo+2*block-2);
        fill(mark.begin(),mark.end(),1);
        for(long long p:ps) {
            if(p*p>hi) break;
            long long j=max(p*p,(lo+p-1)/p*p);
            if(j%2==0) j+=p;
            for(;j<=hi;j+=2*p) mark[(j-lo)/2]=0;
        }
        for(long long j=lo;j<=hi;j+=2) {
            total+=mark[(j-lo)/2];
            if(next<=M && j+1>=bound(next)) f[next++]=total;
        }
    }
    assert(next==M+1 && f[4]==5 && f[6]==8);
    for(int i=2;i<=M;i++) assert(f[i]>f[i-1]);
    vector<int> single;
    for(int n=4;n<=M;n++) {
        int count=0;
        for(int i=1,j=n-1;i<j && count<2;) {
            const int s=f[i]+f[j];
            if(s==f[n]) count++;
            if(s<=f[n]) i++;
            if(s>=f[n]) j--;
        }
        assert(count>0);
        if(count==1) single.push_back(n);
    }
    assert((single==vector<int>{4,6,11,21,54,253,325}));
    printf("A262446 n=4..%d f(%d)=%d singleton indices",M,M,f[M]);
    for(int n:single) printf(" %d",n);
    puts("");
}
void first_occurrences() {
    // Divisors reach each multiple in strictly increasing order.
    constexpr int M=6678671;
    vector<int> last(M+1);
    vector<long long> sum(M+1);
    for(int d=1;d<=M;d++) for(int n=d;n<=M;n+=d) {
        sum[n]+=1LL*last[n]*d;
        last[n]=d;
    }
    const int want[18]={0,4,2,3,25,5,49,7,0,2431,121,11,169,13,6678671,7429,289,17};
    int first[18]={};
    for(int n=2;n<=M;n++) {
        assert(last[n]==n && sum[n]>0);
        long long k=1LL*n*n/sum[n];
        if(k<18 && !first[k]) first[k]=n;
    }
    printf("A251758 first occurrences");
    for(int k=1;k<=17;k++) if(want[k]) {
        assert(first[k]==want[k]);
        printf(" %d=%d",k,first[k]);
    }
    puts("");
}
int main(){four_squares();prime_pairs();first_occurrences();}
