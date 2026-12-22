// g++ -std=c++17 -O3 QuotaCheck.cpp -o QuotaCheck
// The segment generator and the independent minimum-square recursion are
// from the workspace's A159629-boundaries.cpp.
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

#include <array>
#include <iomanip>

// Anchor a single label. In the other two labels each gap may be
// rearranged arbitrarily. Return the first unsatisfied input position,
// or 2*k+2 on success. Target indices [0, 2*r) exclude both squares.
I quota(const uint8_t *a, const uint8_t *b, I k, I r, int anchor) {
    int need[5]={};
    I j=0, total=0;
    for (I i=0;i<=2*k;++i){
        if(i<2*k && a[i]!=anchor){++need[a[i]]; ++total; continue;}
        while(total && j<2*r){
            int c=b[j++];
            if(need[c]){--need[c]; --total;}
        }
        if(total) return i+1;
        if(i==2*k) return 2*k+2;
        while(j<2*r && b[j]!=anchor) ++j;
        if(j==2*r) return i+1;
        ++j;
    }
    throw std::logic_error("unexpected end");
}

// Exhaustively propagate all reachable target anchors for small roots.
// Both input and target have virtual square endpoints.
bool all_choices(const uint8_t *a, const uint8_t *b, I k, I r, int anchor){
    std::vector<I> prev={-1};
    int need[5]={};
    for(I i=0;i<=2*k;++i){
        if(i<2*k && a[i]!=anchor){++need[a[i]];continue;}
        std::vector<I> next;
        for(I j=0;j<=2*r;++j){
            if(!(i==2*k ? j==2*r : j<2*r && b[j]==anchor))continue;
            for(auto t:prev){
                if(t>=j) continue;
                int got[5]={};
                for(I x=t+1;x<j;++x) ++got[b[x]];
                if(got[2]>=need[2] && got[3]>=need[3] && got[4]>=need[4]){
                    next.push_back(j);break;
                }
            }
        }
        prev.swap(next);
        std::fill(need,need+5,0);
    }
    return !prev.empty();
}
int main(int argc,char **argv)try{
    I K=argc>1?std::stoll(argv[1]):10000;
    check(100<=K && K<=200000,"Expected 100 to 200000");
    auto ref=dynamic_labels(100000);
    check(labels(1,100000)==Labels(ref.begin()+1,ref.end()),"minimum-square disagreement");
    I cnt=0,last=0,lastReal=0,extra=0;
    for(I lo=1;lo<=K;lo+=24){
        I hi=std::min(K,lo+23);
        auto src=labels(sq(lo),sq(hi+1));
        auto dst=labels(sq(2*lo+1),sq(2*hi+2));
        for(I k=lo;k<=hi;++k){
            I r=2*k+1;
            auto a=&src[sq(k)-sq(lo)+1], b=&dst[sq(r)-sq(2*lo+1)+1];
            I idx=quota(a,b,k,r,2);
            bool passes=idx>2*k+1;
            if(k<=100){
                check(passes==all_choices(&ref[sq(k)+1],&ref[sq(r)+1],k,r,2),"anchor DP disagreement");
            }
            if(passes || k<=100){
                I i=0;
                for(I j=0;j<2*r && i<2*k;++j) i+=(a[i]==b[j]);
                check(i<2*k || passes,"exact fit missed");
                if(i==2*k)lastReal=k;
                else if(passes)++extra;
            }
            if(passes){++cnt;last=k;}
            if(k==100 || k==1000 || k==10000 || k==K)
                std::cout<<"through "<<k<<" quota passes "<<cnt<<" last "<<last
                         <<" exact last "<<lastReal<<" extra "<<extra
                         <<" first unsatisfied position at endpoint "<<idx<<" of "<<2*k+1<<std::endl;
        }
    }
    std::cout<<"Verified labels through 100000 and all anchor choices through k=100."<<std::endl;
    return 0;
} catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
