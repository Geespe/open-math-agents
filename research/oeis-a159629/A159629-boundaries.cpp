// Measure how many labels fit to either side of (2k)^2.
// g++ -O3 -std=c++17 A159629-boundaries.cpp -o boundaries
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

// A boundary at r=2k with next threshold s=2k+2 requires
// suffix < 2k and prefix + suffix >= 2k. These are the exact
// lengths available on the two sides of r^2.
struct Reading { I prefix, suffix; };
Reading read(const Labels &a, I lo, const Labels &b, I low, I k) {
    I j=0, h=0, mid=sq(2*k)-low, end=sq(2*k+1)-low;
    I i=sq(k)-lo;
    for(I x=sq(2*k-1)-low+1; x<mid && j<2*k; ++x)
        j += a.at(i+1+j) == b.at(x);
    for(I x=end-1; x>mid && h<2*k; --x)
        h += a.at(i+2*k-h) == b.at(x);
    return {j,h};
}

// Test the two full subsequence assertions by an independent scan.
bool reach(const Labels &ref, I k, I r) {
    I n=sq(k);
    for (I z=sq(r)+1; z<sq(2*k+1); ++z)
        if (ref.at(z)==ref.at(n+1) && ++n==sq(k+1)-1)
            return true;
    return false;
}

struct Minimum {
    I v=0, index=0;
    void add(I a,I k) {
        if (!index || a*index<v*k) {v=a;index=k;}
    }
    void show(const char *name) const {
        std::cout << name << " = " << v << "/" << 2*index
                  << " at k=" << index << std::endl;
    }
};

int main(int argc,char** argv) try {
    const I K=argc>1?std::stoll(argv[1]):20000;
    check(K>=86 && K<=250000,"Expected last root between 86 and 250000");
    auto ref=dynamic_labels(100000);
    small_tests(ref);
    I lastSingle=0,lastDouble=0;
    Minimum missing, surplus, left, right;
    for(I lo=1;lo<=K;lo+=32){
        I hi=std::min(K,lo+31), low=sq(2*lo-1);
        auto a=labels(sq(lo),sq(hi+1)), b=labels(low,sq(2*hi+1));
        for(I k=lo;k<=hi;++k){
            auto [p,s]=read(a,sq(lo),b,low,k);
            if(k<=157){
                check(reach(ref,k,2*k)==(s==2*k),"Single disagreement");
                check(reach(ref,k,2*k-1)==(p+s>=2*k),"Double disagreement");
            }
            if(s==2*k) lastSingle=k;
            if(p+s<2*k) lastDouble=k;
            if(k>=86){
                missing.add(2*k-s,k);
                surplus.add(p+s-2*k,k);
                left.add(p,k);
                right.add(s,k);
            }
        }
        if(hi==K || hi%16384==0){
            std::cout<<"Through k="<<hi<<", last single fit: "<<lastSingle
                     <<", last double failure: "<<lastDouble<<" (0 means none)\n";
            missing.show("min(1-suffix/(2k)) since k=86");
            surplus.show("min((prefix+suffix)/(2k)-1) since k=86");
            left.show("min(prefix/(2k)) since k=86");
            right.show("min(suffix/(2k)) since k=86");
            if(lastSingle<86 && lastDouble<86)
                std::cout<<"Boundary valid from k=86 through k="<<hi
                         <<". Last separated input: "<<sq(hi+1)<<"\n"<<std::flush;
        }
    }
} catch(const std::exception& e) {
    std::cerr<<"Incomplete test: "<<e.what()<<'\n';
    return 1;
}


