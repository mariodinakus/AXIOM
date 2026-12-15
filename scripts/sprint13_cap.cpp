// Exact witness search in the Sprint 12 positivity cap.
// Default: the 240 reduced integers in the Sprint 13 completed interval.
// g++ -O3 -std=c++17 scripts/sprint13_cap.cpp -o /tmp/cap && /tmp/cap
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
using I=long long;
I root(I n){I r=std::sqrt((long double)n);while((r+1)*(r+1)<=n)++r;while(r*r>n)--r;return r;}
I mod(I a,I m){return (a%m+m)%m;}
I fourth(I t){return t*t*t*t;}
bool solve(I n){
 I low=root(root(25*n));while(fourth(low)<25*n)++low;
 I high=root(root(26*n));
 for(I t=low;t<=high;++t){
  I a=t*t,N=26*n-a*a,R=root(N);
  for(I d=-R;d<=R;++d){
   I B=root(N-d*d), b0=mod(4*d-3*a,13); if(mod(b0-a,2))b0+=13;
   for(I b=-B+mod(b0+B,26);b<=B;b+=26){
    I C=N-d*d-b*b,c=root(C);if(c*c!=C)continue;
    for(I cc:{c,-c}){
     I X=a-3*b-4*cc,Y=3*a+b-4*d,Z=4*a+cc+3*d,W=4*b-3*cc+d;
     if(X%26||Y%26||Z%26||W%26)continue;
     I x=X/26,y=Y/26,z=Z/26,w=std::abs(W/26);
     if(x<0||y<0||z<0||x*x+y*y+z*z+w*w!=n||x+3*y+4*z!=a)std::abort();
     return true;
    }
   }
  }
 }
 return false;
}
int main(){
 I start=1151860736LL,total=0,good=0;
 for(I n=start;n<start+256;++n)if(n%16){
  ++total;if(solve(n))++good;else std::cout<<"miss "<<n<<"\n";
 }
 std::cout<<start<<" "<<good<<"/"<<total<<std::endl;
 return good==total?0:1;
}
