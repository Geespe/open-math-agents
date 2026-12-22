#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
struct State { uint64_t value; uint32_t seed; };
struct Hit { uint64_t modulus; uint32_t seed; };
Hit check(uint32_t b, uint32_t n) {
    std::vector<State> live;
    for (uint32_t z=1; z<=n; ++z) live.push_back({z,z});
    uint64_t m=n+1;
    for (;;) {
        ++m;
        if(live.size()==1) {
            uint64_t z=live[0].value;
            while(true) {
                if(m>UINT64_MAX/b) abort();
                z=b*z%m;
                if(!z) return {m,live[0].seed};
                ++m;
            }
        }
        uint32_t witness=live.front().seed;
        for (auto &s:live) s.value=b*s.value%m;
        std::sort(live.begin(),live.end(),[](const State &s,const State &t){
            if (s.value==t.value) return s.seed<t.seed;
            return s.value<t.value;
        });
        auto e=std::unique(live.begin(),live.end(),[](const State&s,const State&t){return s.value==t.value;});
        live.erase(e,live.end());
        if (live.front().value==0) live.erase(live.begin());
        if (live.empty()) return {m,witness};
    }
}
int main(int argc, char**argv){
    uint32_t n=atoi(argv[1]), start=argc>2?atoi(argv[2]):2, last=argc>3?atoi(argv[3]):n;
    #pragma omp parallel for schedule(dynamic,1) num_threads(8)
    for(int64_t bb=start; bb<=last; ++bb) {
        auto h=check(bb,n);
        #pragma omp critical
        {std::printf("%lld %llu %u\n",(long long)bb,(unsigned long long)h.modulus,h.seed);std::fflush(stdout);}
    }
}
