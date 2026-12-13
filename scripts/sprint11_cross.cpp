// Orthogonal cross-check. Fix a small first coordinate and solve for z.
// Mark triples with x<=192. For each reduced n, search square offsets,
// grouping the first offsets in descending blocks and stopping at saturation.
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <iostream>
using Z = int64_t;
using Word = uint64_t;
int main(int argc, char **argv) {
    const Z limit=argc==2 ? std::atoll(argv[1]) : 17000000000LL;
    if(limit<344 || limit>17000000000LL || argc>2) return 2;
    Z root=0;
    while ((root+1)*(root+1)<=limit) ++root;
    std::vector<Word> sums(1+limit/64);
    Z triples=0;
    for (Z x=0;x<=192;++x) {
        for(Z t=0;t*t<=x+7*root;++t) {
            Z a=t*t-x;
            if(a<0) continue;
            Z y=std::max<Z>(0,(a-4*root+2)/3);
            // 3y = a (mod 4)
            y+=(3*a-y)%4;
            for (;y<=root && 3*y<=a;y+=4) {
                Z z=(a-3*y)/4;
                Z value=z*z+y*y+x*x;
                if(value<=limit) {
                    sums[value>>6]|=Word(1)<<(value&63);
                    ++triples;
                }
            }
        }
    }
    std::cout<<"M="<<limit<<" x_max=192 triples="<<triples<<std::endl;
    Z gaps=0,last=0,unexpected=0,covered=0;
    for (Z i=limit/64;i>=0;--i) {
        Word goal=0;
        for(int j=0;j<64;j++)
            if((64*i+j)%16!=0 && 64*i+j<=limit) goal|=Word(1)<<j;
        for (Z k=0; goal && k<=256 && k*k<=64*i+63; ++k) {
            Z pos=64*i-k*k;
            if(pos>=0) {
                Word found=sums[pos>>6]>>(pos&63);
                if((pos&63) && size_t((pos>>6)+1)<sums.size())
                    found|=sums[(pos>>6)+1]<<(64-(pos&63));
                covered+=__builtin_popcountll(goal & found);
                goal&=~found;
            } else {
                Word found=sums[0]<<(-pos);
                covered+=__builtin_popcountll(goal & found);
                goal&=~found;
            }
        }
        while(goal) {
            Z n=i*64+__builtin_ctzll(goal);
            goal&=goal-1;
            Z t=257;
            while(t*t<=n && !(sums[(n-t*t)/64] & (Word(1)<<((n-t*t)%64)))) ++t;
            if(t*t<=n) {
                last=std::max(t,last);
                ++covered;
            } else {
                if(++gaps<=10) std::cout<<"gap "<<n<<std::endl;
                if(n!=8 && n!=24 && n!=40 && n!=344) ++unexpected;
            }
        }
    }
    std::cout<<"represented="<<covered<<" max_late_w="<<last<<" gaps="<<gaps
             <<" unexpected="<<unexpected<<std::endl;
    return unexpected || gaps!=4 || covered+gaps!=limit-limit/16;
}
