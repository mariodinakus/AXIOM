// A343812 exact 64-bit search. g++ -O3 -std=c++17
#include <vector>
#include <unordered_map>
#include <iostream>
using namespace std;
int main(){const int N=50000,M=700000;vector<bool> p(M+1,true);p[0]=p[1]=false;vector<int> primes;for(int i=2;i<=M;i++){if(p[i]){primes.push_back(i);if(1LL*i*i<=M)for(int j=i*i;j<=M;j+=i)p[j]=false;}}if(primes.size()<N)return 1;unordered_map<long long,int> seen;long long S=0;int ct=0;for(int i=0;i<N;i++){S+=primes[i];long long a=0;for(int j=0;j<=i;j++)a+=S%primes[j];auto [it,ok]=seen.emplace(a,i+1);if(!ok){cout<<it->second<<" "<<i+1<<" "<<a<<endl;ct++;}}cout<<"N="<<N<<" collisions="<<ct<<endl;}
