// g++ -O3 -std=c++17 scripts/sprint10_pascal.cpp -lgmpxx -lgmp -o /tmp/pascal
// /tmp/pascal 20000
// Within a row the distinct values are the increasing first half.
// For an AP a<b<c<d, c<2b and a=2b-c, d=2c-b. Test ALL such b,c.
// A low-word filter only rejects impossible pairs. Survivors get exact GMP checks.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
    const int limit=argc==2?atoi(argv[1]):20000;
    assert(19<=limit && limit<=100000);
    vector<mpz_class> row(limit/2+1);
    row[0]=1;
    unsigned long long examined=0,passed=0,found=0;
    for(int n=0;n<=limit;n++) {
        const int hi=n/2;
        if(n>0 && n%2==0) row[hi]=row[hi-1]*2;
        for(int i=(n-1)/2;i>0;i--) row[i]+=row[i-1];
        if(n==19) assert(row[4]==3876 && row[6]==27132 && row[7]==50388);
        unordered_set<unsigned long> residues;
        residues.reserve(2*(hi+1));
        for(int i=0;i<=hi;i++) residues.insert(row[i].get_ui());
        for(int j=1;j+2<=hi;j++) {
            mpz_class twice=2*row[j];
            const unsigned long b=row[j].get_ui();
            for(int k=j+1;k<hi && row[k]<twice;k++) {
                examined++;
                const unsigned long c=row[k].get_ui();
                if(!residues.count(2*b-c) || !residues.count(2*c-b)) continue;
                passed++;
                mpz_class a=twice-row[k], d=2*row[k]-row[j];
                if(binary_search(row.begin(),row.begin()+j,a) &&
                   binary_search(row.begin()+k+1,row.begin()+hi+1,d)) {
                    printf("AP4 row=%d middle indices=%d,%d\n",n,j,k);
                    found++;
                }
            }
        }
        if(n%1000==0 || n==limit) {
            printf("through=%d pairs=%llu modular_survivors=%llu ap4=%llu\n",n,examined,passed,found);
            fflush(stdout);
        }
    }
}
