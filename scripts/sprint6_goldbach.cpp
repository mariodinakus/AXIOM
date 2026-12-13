// Exact NTT convolution, no floating point. Coefficients < 2,000,001 < P.
// g++ -O3 -std=c++17 sprint6_goldbach.cpp && ./a.out
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
constexpr int P=998244353;
int pw(int a,int b){long long r=1;while(b){if(b&1)r=r*a%P;a=1LL*a*a%P;b>>=1;}return r;}
void ntt(vector<int>&a,bool inv){int n=a.size();for(int i=1,j=0;i<n;i++){int b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)swap(a[i],a[j]);}for(int l=2;l<=n;l*=2){int w0=pw(3,(P-1)/l);if(inv)w0=pw(w0,P-2);for(int i=0;i<n;i+=l){long long w=1;for(int j=0;j<l/2;j++){int u=a[i+j],v=w*a[i+j+l/2]%P;a[i+j]=(u+v)%P;a[i+j+l/2]=(u-v+P)%P;w=w*w0%P;}}}if(inv){int z=pw(n,P-2);for(auto &x:a)x=1LL*x*z%P;}}
int main(){const int N=1000000,M=4*N;vector<bool> p(M+1,true);p[0]=p[1]=false;for(int i=2;i*i<=M;i++)if(p[i])for(int j=i*i;j<=M;j+=i)p[j]=false;int L=1;while(L<4*N)L*=2;vector<int>a(L);for(int i=0;i<2*N;i++)a[i]=p[2*i+1];ntt(a,false);for(auto &x:a)x=1LL*x*x%P;ntt(a,true);auto g=[&](int m){return (a[m-1]+p[m]*(m%2))/2;};int last=0,count=0,eq=0,lastEq=0;for(int m=1;m<=N;m++){if(2*g(m)<g(2*m)){last=m;count++;}if(2*g(m)==g(2*m)){lastEq=m;eq++;}}cout<<"N="<<N<<" strict count="<<count<<" last="<<last<<" G(2m)="<<g(last)<<" G(4m)="<<g(2*last)<<" equality count="<<eq<<" last equality="<<lastEq<<endl;}
