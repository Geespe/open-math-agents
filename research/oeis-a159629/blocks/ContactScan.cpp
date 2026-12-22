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

// First contacts with 4n, and all one-block fits at r=2k+1.
// The segment generator is from A159629-boundaries.cpp.
int main(int argc, char** argv) try {
    const I K=argc>1?std::stoll(argv[1]):10000;
    check(K>=100 && K<=200000,"Use 100..200000");
    auto ref=dynamic_labels(100000);
    small_tests(ref);
    I last=0,passes=0,top=0;
    std::cout<<"seed first_index_at_or_below_4n slack\n";
    for (I m=3;m<=43;++m) {
        I n=1,y=sq(m);
        while(n<9409 && y>4*n) {++n; y=step(ref,y,n);}
        if(y<=4*n) {
            check(4*n-y<=2,"overshoot");
            I k=root(n-1), h=n-k*k;
            check(3*h>=4*k+1 && k>=m-2,"first contact test");
            std::cout<<m<<" "<<n<<" "<<4*n-y<<"\n";
            top=m;
        } else {
            check(m==43 && y==sq(196),"unexpected first contact at 97^2");
            std::cout<<"Seed 43 is still above 4n at n=9409 with value "<<y<<"\n";
        }
    }
    check(top==42,"unexpected last small seed");
    std::cout<<"one_block_fit_k first_contact_h slack\n";
    for(I lo=1;lo<=K;lo+=32){
        I hi=std::min(K,lo+31),base=sq(2*lo+1);
        auto a=labels(sq(lo),sq(hi+1)), b=labels(base,sq(2*hi+2));
        for(I k=lo;k<=hi;++k){
            I y=sq(2*k+1),cap=sq(2*k+2),n=sq(k),i=0;
            I x=y-base, end=cap-base, req=n-sq(lo);
            // A contact can be extended up to the endpoint by taking 4 times each input.
            for(;x<end && i<2*k;){
                ++x;
                i+=b[x]==a[req+i+1];
                if(base+x<=4*(n+i))break;
            }
            if(i==2*k && base+x>4*(n+i)){++i; x=end;}
            bool fit=base+x<=4*(n+i);
            if(k<=150){
                I v=y;
                for(I j=1;j<=2*k+1;++j)v=step(ref,v,n+j);
                check(fit==(v==cap),"forward comparison");
            }
            if(fit){
                check(i*3>=4*k+1 && 4*(n+i)-base-x<=2,"contact constraint");
                ++passes;last=k;
                std::cout<<k<<" "<<i<<" "<<4*(n+i)-base-x<<"\n";
            }
        }
    }
    std::cout<<"Through k="<<K<<" fits="<<passes<<" last="<<last<<"\n";
    if(last<97)std::cout<<"All m>=43 remain strictly above 4n for 1<=n<="<<sq(K+1)<<"\n";
    return 0;
} catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
