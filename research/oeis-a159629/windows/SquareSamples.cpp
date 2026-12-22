#define main old_phases_program
#include "AllPhases.cpp"
#undef main
#include <set>
#include <array>

// For each seed record the entire list of square outputs, in order.
// The labels array is one-based after inserting the dummy c(0).
std::vector<I> walk(int m, int K, const Labels& c) {
    std::vector<I> r(K+1);
    I y=sq(m), n=1;
    for (int k=1;k<=K;k++) {
        while (n<sq(k)) y=step(c,y,++n);
        check(sq(root(y))==y,"non-square at a square");
        r[k]=y;
    }
    return r;
}

int main(int argc, char** argv) {
    int K=argc>1 ? std::stoi(argv[1]) : 3000;
    check(144<=K && K<=4000,"use 144..4000");
    auto c=labels(1,sq(2*K+480));
    c.insert(c.begin(),0);
    auto ref=dynamic_labels(100000);
    check(std::equal(ref.begin(),ref.end(),c.begin()),"label audit");
    const auto base=walk(2,K,c);
    int tests=0;
    std::cout<<"Square roots k=1.."<<K<<". Each column counts the intersection among the first floor(K/d) samples.\n";
    std::cout<<"m gap_at_K first_same_root d=1 2 3 4 5 6 8 12 16 24 32 48 64\n";
    for(int m: {3,8,24,25,42,43,50,60,75,83,100,120,160,200,240,300,350,400}) {
        auto upper=walk(m,K,c);
        int first=0;
        for(int k=1;k<=K;k++) {
            check(upper[k]>=base[k],"monotonicity");
            if(upper[k]==base[k] && !first) first=k;
            if(first) check(upper[k]==base[k],"meeting");
        }
        std::cout<<m<<" "<<root(upper[K])-root(base[K])<<" "<<first;
        for(int d: {1,2,3,4,5,6,8,12,16,24,32,48,64}) {
            int N=K/d, hits=0;
            std::set<I> sampled;
            for(int i=1;i<=N;i++) sampled.insert(base[i*d]);
            int off=0, j=1;
            for(int i=1;i<=N;i++) {
                const int u=i*d;
                while(j<=N && base[j*d]<upper[u]) ++j;
                bool match=(j<=N && base[j*d]==upper[u]);
                check(match==(sampled.count(upper[u])!=0),"set vs two-pointer");
                if (!match) continue;
                ++hits;
                if(i==j) continue;
                check(j>i,"rank ordering");
                if (u+d<=K) ++off;
                for(int k=u;k<=std::min(j*d,K);k++){
                    check(upper[k]-base[k]>=sq(j*d)-sq(u),"interval bound");
                    ++tests;
                }
            }
            int bad=0;
            for(int k=1;k<=K;k++) bad+=upper[k]>base[k]+I(d-1)*k;
            check(d*off<=bad,"disjoint blocks");
            std::cout<<" "<<hits;
        }
        std::cout<<"\n";
    }
    std::cout<<tests<<" intermediate-square inequalities checked. Zero in first_same_root means no meeting at squares through K.\n";
}
