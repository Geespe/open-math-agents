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



int main(){
  auto col=labels(1,2000000); col.insert(col.begin(),0);
  I best=0,bn=1,bm=0,a=0,b=0,d=0;
  for(I lo=2;lo<=50000 && !a;){
    I hi=std::min<I>(50000,lo+20000000/(lo+5000));
    auto out=labels(lo*lo,sq(hi+100));
    for(I m=lo;m<=hi && !a;++m){
    I y=m*m,w=0,t=0;
    
    for(I n=2;n<=3000;++n){
      I x=y;
      while(out.at(++y-lo*lo)!=col[n]){}
      if(col[n]==2){ w+=y-x-1; ++t; }
      if(w*bn>best*n){best=w;bn=n;bm=m;}
      if(!a && w==n && col[n]==2){a=m;std::cout<<"first equal along seed scan "<<m<<" "<<n<<" "<<w<<" "<<y<<"\n";}
      if(!b && w>n){b=m;std::cout<<"first over along seed scan "<<m<<" "<<n<<" "<<w<<" "<<y<<"\n";}
      if(!d && w+t>n){d=m;std::cout<<"first full over "<<m<<" "<<n<<" "<<w<<" "<<w+t<<" "<<y<<"\n";}
    }
  }
  lo=hi+1;}
  std::cout<<"sample max "<<bm<<" "<<bn<<" "<<best<<"\n";
}

