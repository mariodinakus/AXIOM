// Witness coverage on 1..M away from multiples of 16. C++17.
// The y cutoff is for speed. Every remaining gap causes an error except
// for the four bases proved impossible separately by Lean.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using U = uint64_t;
constexpr I side = 128;
constexpr I first = 256;
constexpr I block = 8192;
constexpr U reduced = ~U(0x0001000100010001);
int main(int argc, char **argv) {
    I M = argc==2 ? atoll(argv[1]) : 17000000000LL;
    if (M<344 || M>17000000000LL || argc>2) return 2;
    I L=0;
    while ((L+1)*(L+1)<=M) ++L;
    I words = M/64+1;
    vector<U> T(words);
    I hits=0, count=0;
    for (I t=0;t*t<=5*L+3*side;++t) {
        for (I y=0;y<=side && 3*y<=t*t;++y) {
            I a=t*t-3*y;
            for (I z=max<I>(0,(a-L+3)/4);z<=min(L,a/4);++z) {
                I x=a-4*z, q=x*x+y*y+z*z;
                if(q<=M) {
                    T[q/64] |= U(1)<<(q%64);
                    ++hits;
                }
            }
        }
    }
    for(U v:T) count+=__builtin_popcountll(v);
    cout<<"M="<<M<<" y_max="<<side<<" triples="<<hits<<" distinct="<<count<<endl;
    vector<U> R(block);
    I residual=0, gaps=0, err=0, total=0, max_w=0;
    for (I lo=0;lo<words;lo+=block) {
        I high=min(lo+block,words);
        fill(R.begin(),R.end(),0);
        for (I w=0;w<=first;++w) {
            I off=w*w/64, k=w*w%64;
            I i=max(lo,off);
            if(i>=high) break;
            if(!k) {
                for(;i<high;++i) R[i-lo]|=T[i-off];
            } else {
                if(i==off) {R[i-lo]|=T[0]<<k; ++i;}
                for(;i<high;++i) R[i-lo]|=(T[i-off]<<k)|(T[i-off-1]>>(64-k));
            }
        }
        for(I i=lo;i<high;++i) {
            U mask=reduced;
            if(i==words-1) mask&=~U(0)>>(63-M%64);
            total+=__builtin_popcountll(mask);
            U left=mask & ~R[i-lo];
            while(left) {
                I n=64*i+__builtin_ctzll(left);
                left &= left-1;
                ++residual;
                bool ok=false;
                for (I w=first+1;w*w<=n;++w) {
                    I q=n-w*w;
                    if ((T[q/64]>>(q%64)) & 1) {
                        ok=true;
                        max_w=max(max_w,w);
                        break;
                    }
                }
                if(!ok) {
                    if(++gaps<=30) cout<<"gap "<<n<<endl;
                    if(n!=8 && n!=24 && n!=40 && n!=344) ++err;
                }
            }
        }
    }
    cout<<"reduced="<<total<<" residual="<<residual<<" max_late_w="<<max_w
        <<" represented="<<total-gaps<<" gaps="<<gaps<<" unexpected="<<err<<endl;
    return err || gaps!=4 || total!=M-M/16;
}
