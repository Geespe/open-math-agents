/*
  A240697. Verify gap-six witnesses for all n in [1,N] except a small set.
  Build: g++ -O3 -march=native -fopenmp -std=c++17 cover.cpp -o cover
  Run:   ./cover 10000000000 6
  A set bit at i means that 2i+1 and 2i+7 are both prime.
  Sums i+j=n-4 with j>=i+3 give disjoint (possibly touching) pairs.
  The first block is scanned directly. Subsequent blocks use a segmented
  Eratosthenes sieve, and inspect 64 consecutive n by a shifted word.
*/
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <array>
#include <chrono>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=1<<20, M=(1<<18)-4;
vector<int> primes, lefts;
const vector<U> excluded={1,2,3,4,5,6,7,8,9,10,16,19,31,34,44,64,76,79,86,124,139,181,229,259,269,274,314,391,404,484,499,604,619,691,709,716,859,1054,1129,1399,1469,1559,1574,2729,4006,5804};
vector<uint8_t> odd(U lo,int len){
    // The entry at k represents 2*(lo+k)+1.
    vector<uint8_t> a(len,1);
    if(lo==0) a[0]=0;
    for(U p:primes){
        U first=(p*p-1)/2;
        if(first>=lo+len) break;
        if(first<lo)first+=((lo-first+p-1)/p)*p;
        for(int j=int(first-lo);j<len;j+=int(p))a[j]=0;
    }
    return a;
}
bool trial(U x){
    if(x%2==0)return x==2;
    for(U d=3;d*d<=x;d+=2)if(x%d==0)return false;
    return x>1;
}
int main(int argc,char**argv){
    U N=argc>1?stoull(argv[1]):10000000;
    assert(N>=10000 && N<=100000000000ULL && excluded.size()==46);
    int nth=argc>2?stoi(argv[2]):4;
    auto start=chrono::steady_clock::now();
    for(int p=3;U(p)*p<=2*N+2*B+64;p+=2)if(trial(p))primes.push_back(p);
    auto a=odd(0,B+4);
    for(int i=1;i<=M;i++)if(a[i]&&a[i+3])lefts.push_back(i);
    // Independent check of all six bypass witnesses.
    for(auto z:vector<array<int,3>>{{5,3,2},{7,3,4},{8,3,2},{9,5,2},{10,3,4},{716,3,2}}){
        auto [n,p,d]=z;
        assert(p+d<=n&&trial(p)&&trial(p+d)&&trial(2*n-p)&&trial(2*n-p-d));
    }
    vector<U> missed;
    U worstN=0;int worstI=0;
    for(int n=1;U(n)<=N&&n<B;n++){
        int witness=0;
        for(int i:lefts){
            if(2*i+7>n)break;
            int j=n-4-i;
            if(a[j]&&a[j+3]){witness=i;break;}
        }
        if(!witness)missed.push_back(n);
        else if(worstI<witness){worstI=witness;worstN=n;}
    }
    assert(missed==excluded);
    cout<<"direct block OK; candidates="<<lefts.size()<<" max p="<<2*lefts.back()+1<<endl;
    int blocks=int(N/B);
    #pragma omp parallel for schedule(dynamic,1) num_threads(nth)
    for(int b=1;b<=blocks;b++){
        U base=U(b)*B, lo=base-M-4;
        int len=int(min<U>(B,N-base+1));
        auto v=odd(lo,len+M+3);
        vector<U> pairs((len+M+63)/64+1);
        for(int k=0;k<len+M;++k)if(v[k]&&v[k+3])pairs[k/64]|=U(1)<<(k%64);
        int best=0; U bestn=0;
        vector<U> holes;
        for(int w=0;w<len;w+=64){
            U rem=(len-w>=64)?~U(0):((U(1)<<(len-w))-1);
            // bit h tests j=base+w+h-4-i, relative offset w+h+M-i.
            // Since base >= 2*M+7 we always have j>=i+3 here.
            for(int i:lefts){
                int k=w+M-i,t=k&63;
                U hit=pairs[k>>6]>>t;
                if(t)hit|=pairs[(k>>6)+1]<<(64-t);
                U prev=rem;
                rem&=~hit;
                if(!rem){
                    if(i>best){best=i;bestn=base+w+__builtin_ctzll(prev);}
                    break;
                }
            }
            while(rem){holes.push_back(base+w+__builtin_ctzll(rem));rem&=rem-1;}
        }
        if(best){
            U p=2*best+1,q=2*bestn-6-p;
            assert(p+6<=q&&trial(p)&&trial(p+6)&&trial(q)&&trial(q+6));
        }
        #pragma omp critical
        {
            if(best>worstI||(best==worstI&&bestn<worstN)){worstI=best;worstN=bestn;}
            missed.insert(missed.end(),holes.begin(),holes.end());
            if(b%1024==0)cout<<"block "<<b<<" of "<<blocks<<", misses so far "<<missed.size()<<endl;
        }
    }
    sort(missed.begin(),missed.end());
    cout<<"N="<<N<<" missing="<<missed.size()<<" covered="<<N-missed.size()<<"\n";
    for(U n:missed)cout<<n<<" ";
    cout<<"\nLargest first p = "<<2*worstI+1<<" at n = "<<worstN<<"\n";
    cout<<"wall time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s"<<endl;
    if(missed!=excluded)return 1;
    cout<<"PASS. All other n admit a gap-six witness."<<endl;
}
