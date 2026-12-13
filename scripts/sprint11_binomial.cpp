// Recheck the published OEIS Open witness against the unrestricted
// binomial-top form (allowing all four zero terms). This is a superset
// of the shifted-index version. All square decisions are exact.
#include <cstdint>
#include <vector>
#include <cmath>
#include <iostream>
using Z = int64_t;
constexpr Z N=896315812331399LL;
constexpr int mod=3*5*7*11*13;
bool squares[mod];
std::vector<Z> values(int k) {
    std::vector<Z> out{0};
    Z x=1;
    for (Z i=k;x<=N;++i) {
        out.push_back(x);
        x=Z(__int128(x)*(i+1)/(i+1-k));
    }
    return out;
}
bool square(Z n) {
    if (!squares[n%mod]) return false;
    Z r=Z(std::sqrt(double(n)));
    while (r*r>n) --r;
    while ((r+1)*(r+1)<=n) ++r;
    return r*r==n;
}
int main() {
    for (Z i=0;i<mod;++i) squares[(i*i)%mod]=true;
    auto X=values(4), Y=values(6), Zs=values(8);
    Z count=0, possible=0;
    for(Z z:Zs) for(Z y:Y) {
        if(z+y>N) break;
        Z d=N-z-y;
        for(Z x:X) {
            if(x>d) break;
            ++count;
            if(square(8*(d-x)+1)) ++possible;
        }
    }
    std::cout<<"N="<<N<<" c4="<<X.size()<<" c6="<<Y.size()<<" c8="<<Zs.size()
             <<" feasible_triples="<<count<<" representations="<<possible<<'\n';
    return possible!=0;
}
