// g++ -std=c++17 -O3 -march=native scripts/sprint10_wheel.cpp -o /tmp/wheel
// /tmp/wheel > /tmp/wheel.csv
// Integer-only cyclic sieve for OEIS A289827. Each row gives the minimum
// inclusive span of pi(m) slots coprime to W. A span > m rules out equality
// for every n >= max(m,23), with the remaining small starts checked directly.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;

// If pi(m)=k primes fit, take their first one as the window origin.
// At every remaining prime p<=k at least one residue must be unused.
// Zero cannot be dropped (the origin is selected). An already absent
// residue stays absent under further deletions. Larger p are automatic.
constexpr int extra[] = {29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,1009};

bool feasible(const int* a, int len, int k, int step) {
    for (;extra[step]<=k;step++) {
        const int p=extra[step];
        int freq[256]={};
        for(int i=0;i<len;i++) freq[a[i]%p]++;
        if(*min_element(freq+1,freq+p)==0) continue;
        for(int r=1;r<p;r++) {
            if(len-freq[r]<k) continue;
            int b[320], sz=0;
            for(int i=0;i<len;i++) if(a[i]%p!=r) b[sz++]=a[i];
            if(feasible(b,sz,k,step+1)) return true;
        }
        return false;
    }
    return true;
}

bool possible(const vector<int>& pos, int N, int m, int k) {
    for(int i=0;i<N;i++) {
        if(pos[i+k-1]-pos[i]>=m) continue;
        int a[320],len=0;
        while(pos[i+len]-pos[i]<m) {
            assert(len<320);
            a[len]=pos[i+len]-pos[i];
            len++;
        }
        if(feasible(a,len,k,0)) return true;
    }
    return false;
}

int main(int argc, char **argv) {
    constexpr int M = 1288;
    constexpr int W = 2*3*5*7*11*13*17*19*23;
    vector<int> pi(2*M+1);
    for (int n=2; n<=2*M; n++) {
        bool prime=true;
        for(int d=2; d*d<=n; d++) if(n%d==0) {prime=false; break;}
        pi[n]=pi[n-1]+prime;
    }
    vector<unsigned char> ok(W,1);
    for(int p: {2,3,5,7,11,13,17,19,23})
        for(int j=0; j<W; j+=p) ok[j]=0;
    vector<int> pos;
    pos.reserve(36495360+M+1);
    for(int i=0;i<W;i++) if(ok[i]) pos.push_back(i);
    const int N=pos.size();
    assert(N==36495360);
    for(int i=0;i<=M;i++) pos.push_back(pos[i]+W);
    vector<int> span(pi[M]+1);
    for(int k=pi[11];k<=pi[M];k++) {
        int best=W;
        for(int i=0;i<N;i++) best=min(best,pos[i+k-1]-pos[i]+1);
        span[k]=best;
    }
    const int limit=argc==2?atoi(argv[1]):M;
    if(limit<11 || limit>M) return 2;
    puts("start_m,end_m,pi_m,min_span_23,first_not_excluded");
    for(int m=11;m<=limit;) {
        const int k=pi[m];
        int end=m;
        while(end<limit && pi[end+1]==k) end++;
        for(int x=m;x<=end;x++) for(int n=x;n<23;n++) assert(pi[n+x]-pi[n]<pi[x]);
        int left=max(span[k],m), right=end+1;
        if(left<=end) {
            // Search the constant-pi block for a surviving admissible set.
            // Existence at one length implies existence at all larger
            // lengths in this block. Test the largest length first.
            if(!possible(pos,N,end,k)) left=end+1;
            else {
                right=end;
                while(left<right) {
                    int mid=(left+right)/2;
                    if(possible(pos,N,mid,k)) right=mid;
                    else left=mid+1;
                }
            }
        }
        printf("%d,%d,%d,%d,%d\n",m,end,k,span[k],left<=end?left:0);
        fflush(stdout);
        m=end+1;
    }
}
