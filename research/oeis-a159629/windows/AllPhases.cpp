// Test independent cyclic half-windows for OEIS A159629.
// g++ -O3 -std=c++17 AllPhases.cpp -o AllPhases
// The label generator and direct tests are from verify_A159629.cpp.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Labels = std::vector<std::uint8_t>;

I sq(I x) { return x * x; }

I root(I n) {
    I r = static_cast<I>(std::sqrt(static_cast<double>(n)));
    while (sq(r) > n) --r;
    while (sq(r + 1) <= n) ++r;
    return r;
}

void check(bool test, const char *message) {
    if (!test) throw std::runtime_error(message);
}

// Lagrange bounds c by four. Legendre characterizes exactly the four-square
// case as 4^a (8b+7). Enumerate sums of two positive squares, and finally
// overwrite perfect squares. Store only the inclusive interval [lo,hi].
Labels labels(I lo, I hi) {
    check(1 <= lo && lo <= hi && hi - lo < 80000000, "Invalid segment");
    Labels out(hi - lo + 1, 3);
    for (I power = 1; 7 * power <= hi; power *= 4) {
        I step = 8 * power;
        I first = lo + (7 * power + step - lo % step) % step;
        for (I n = first; n <= hi; n += step) out[n - lo] = 4;
    }
    for (I y = 1; 2 * sq(y) <= hi; ++y) {
        I x = lo > 2 * sq(y) ? root(lo - sq(y) - 1) + 1 : y;
        for (; sq(x) + sq(y) <= hi; ++x) out[sq(x) + sq(y) - lo] = 2;
    }
    for (I r = root(lo - 1) + 1; sq(r) <= hi; ++r) out[sq(r) - lo] = 1;
    return out;
}

// Independent method using c(n)=1+min c(n-r^2) for 1<=r^2<=n.
Labels dynamic_labels(I last) {
    Labels out(last + 1, 255);
    out[0] = 0;
    for (I n = 1; n <= last; ++n)
        for (I r = 1; sq(r) <= n; ++r)
            out[n] = std::min<int>(out[n], 1 + out[n - sq(r)]);
    return out;
}

I step(const Labels &ref, I y, I n) {
    do { ++y; } while (ref.at(y) != ref.at(n));
    return y;
}

void small_tests(const Labels &ref) {
    I end = static_cast<I>(ref.size()) - 1;
    for (I lo = 1; lo <= end; lo += 997) {
        auto part = labels(lo, std::min(end, lo + 996));
        check(std::equal(part.begin(), part.end(), ref.begin() + lo),
              "Segmented labels disagree with minimum-square dynamic program");
    }
    const int published[] = {
        4,5,6,9,10,11,15,17,25,26,27,30,32,33,39,49,50,52,54,58,59,62,
        63,66,81,82,83,87,89,91,92,97,99,101,102,121,122,123,124,125,128,
        129,131,132,136,138,143,147,169,170,171,173,178,179,183,184,186,
        193,195,199,200,201,207
    };
    I y = 4, n = 1;
    for (int z : published) {
        check(y == z, "OEIS prefix mismatch");
        y = step(ref, y, ++n);
    }
    std::cout << "Verified labels through " << end << " and all 63 OEIS terms.\n";
    std::cout << "First equal index for seeds m=3,...,24\n";
    for (I m = 3; m <= 24; ++m) {
        I a = 4, b = sq(m);
        n = 1;
        while (a != b) {
            ++n;
            a = step(ref, a, n);
            b = step(ref, b, n);
        }
        std::cout << m << " -> " << n << '\n';
    }
}


// Independent windows of length k+1. A target interval is circular,
// but the source half that wraps contains just one extra initial letter.
bool fits_window(const Labels& a, const Labels& b, int start, int pos, int len, int cap) {
    const int n=int(a.size()), m=int(b.size());
    int j=start, e=start+len;
    for(int z=pos;z<pos+cap && j<e;++z) j+=a[j%n]==b[z%m];
    return j==e;
}
bool direct(const Labels &a, const Labels &b){
    int j=0; for(auto z:b) if (z==a[j] && ++j==(int)a.size()) return true;
    return false;
}
// Enlarge each target window by the possible rounding loss.
// Return 1 if both halves fail every window on this grid.
unsigned grid(const Labels &a, const Labels &b, int k, int factor, int phase=0) {
    const int d=2*k+2,L=2*k+2;
    int s=(d+factor-1)/factor;
    for(int i:{phase,phase+k}) for(int q=0;q*s<=d;++q){
        int extra=std::min(s-1,d-q*s);
        if(fits_window(a,b,i,i+q*s,k+1,L+extra))return 0;
    }
    return 1;
}
bool anycheap(const Labels& a,const Labels& b,int k,int i) {
    const int D=2*k+2,m=4*k+2;
    // Earliest end is nondecreasing in the lower bound on target start.
    int u=0;
    while(u<=D){
        while(u<=D && a[i]!=b[(i+u)%m])u++;
        if(u>D) return false;
        int j=i+1, z=i+u+1;
        const int stop=i+D+2*k+2;
        while(z<stop && j<=i+k){j+=a[j%(2*k)]==b[z%m]; ++z;}
        if(j<=i+k)return false;
        if(z<=i+u+2*k+2)return true;
        u=z-i-(2*k+2);
    }
    return false;
}
bool brutecheap(const Labels& a,const Labels& b,int k,int i) {
    for(int u=0;u<=2*k+2;++u)
        if(a[i]==b[(i+u)%(4*k+2)] && fits_window(a,b,i,i+u,k+1,2*k+2))return true;
    return false;
}
// Check the statements of the finite certificates using plain scans.
void test_certificates(){
    auto c=labels(1,764*764);
    c.insert(c.begin(),0);
    for(int m=25;m<=43;++m){
        I y=sq(m);
        const int stop=m==43?381*381:7392;
        for(int n=2;n<=stop;++n){
            y=step(c,y,n);
            if(m==43 || n<7392)check(4*n<y,"early contact");
        }
        check(y==(m==43?sq(764):29568),"certificate endpoint");
    }
    std::cout<<"Checked first contact at 7392 for seeds 25-42, and separation from 4n for seed 43 through 145161.\n";
}
int main(int argc, char **argv) try {
    const int K=argc>1?std::stoi(argv[1]):2500;
    check(100<=K && K<=100000,"Use K in [100,100000]");
    auto ref=dynamic_labels(100000);
    small_tests(ref); test_certificates();
    std::vector<int> passes,gridpasses; int tot=0,exact=0,both=0,pass=0,last=0,glast=0;
    constexpr int factor=8;
    std::cout<<"Full one-block fits at";
    for(I lo=1;lo<=K;lo+=32){
        I hi=std::min<I>(K,lo+31), low=sq(2*lo+1);
        auto x=labels(sq(lo),sq(hi+1)), y=labels(low,sq(2*hi+2));
        for(int k=int(lo);k<=hi;++k){
            auto ax=x.begin()+sq(k)-sq(lo)+1;
            auto by=y.begin()+sq(2*k+1)-low+1;
            Labels a(ax,ax+2*k), b(by,by+4*k+2);
            bool fit=direct(a,b);
            if(fit){std::cout<<" "<<k; ++exact;}
            if(k<=3)continue;
            bool l=anycheap(a,b,k,0), r=anycheap(a,b,k,k);
            if(k<=350)check(l==brutecheap(a,b,k,0) && r==brutecheap(a,b,k,k),"exhaustive mismatch");
            check(!fit||l||r,"packing without a cheap half");
            if(l||r){++tot; last=k;}
            if(l&&r)++both;
            if(grid(a,b,k,factor))check(!l&&!r,"grid mismatch");
            else {
                ++pass;glast=k;
                bool all=l||r, g=true;
                for(int i=1;(g || all) && i<k;++i){
                    if(grid(a,b,k,factor,i))g=false;
                    if(all) {
                        bool u=anycheap(a,b,k,i),v=anycheap(a,b,k,i+k);
                        if(k<=150)check(u==brutecheap(a,b,k,i) && v==brutecheap(a,b,k,i+k),"phase cross-check");
                        if(!u && !v)all=false;
                    }
                }
                check(!all||g,"inconsistent grid phase"); if(all) passes.push_back(k);
                if(g) gridpasses.push_back(k);
                check(!fit || all,"a true fit failed a phase");
            }
        }
    }
    std::cout<<"\nLast root "<<K<<" full fits from 1: "<<exact
             <<"\nFrom 4, roots with either cheap half: "<<tot<<", last "<<last
             <<", both cheap "<<both<<"\nRoots from 4 not excluded by the 8-part grid: "<<pass<<", last "<<glast<<"\n";
    for(const auto& v:{passes,gridpasses}){
        std::cout<<(v==passes?"Exact half-windows":"Grid half-windows")<<", all phases pass (k>=4): "<<v.size()<<", last "<<(v.empty()?0:v.back())<<". Survivors k>=97:";
        for(int k:v)if(k>=97)std::cout<<" "<<k;
        std::cout<<"\n";
    }
    return 0;
} catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
