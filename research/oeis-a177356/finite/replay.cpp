#include <iostream>
#include <set>
#include <cstdint>
int main(){
    uint64_t b,claimed,w;
    std::set<uint64_t> bases;
    const uint64_t N=10000;
    uint64_t top=0,topb=0,topw=0,calls=0;
    while(std::cin>>b>>claimed>>w){
        if(b<2 || b>N || !bases.insert(b).second || w<1 || w>N) return 1;
        uint64_t v=w,m=N+1;
        do {
            ++calls;
            ++m;
            v=(v*b)%m;
        } while (v && m<claimed);
        if(v || m!=claimed) return 2;
        if(m>top) {top=m;topb=b;topw=w;}
    }
    std::cout<<"count "<<bases.size()<<" max "<<top<<" base "<<topb<<" seed "<<topw<<" updates "<<calls<<"\n";
    return bases.size()!=N-1;
}
