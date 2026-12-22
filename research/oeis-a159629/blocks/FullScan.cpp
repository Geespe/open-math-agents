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


struct Stream {
    I lo=0;
    Labels part;
    int at(I n) {
        if(n<lo || n>=lo+(I)part.size()) {
            lo=n;
            part=labels(n,n+3999999);
        }
        return part[n-lo];
    }
};

// Statistics are accumulated on dyadic ranges [K,2K). No prescribed roots.
#include <iomanip>
struct Group {
    I B=0,V=0,M=0,U=0,G=0,W=0,J=0;
    I Wtail=0,Jtail=0,pos=0,neg=0,endU=0,big=0,small=0;
    long double ledger=0., corrected=0., absolute=0., rate=0.;
    void print(I m, I K, I rootEnd, long double L) const {
        I D=K*(3*K-1);
        check(B-D==pos-neg,"deviation identity");
        std::cout<<m<<','<<K<<','<<rootEnd<<','<<D<<','<<M<<','<<U<<','<<B<<','<<V<<','
        <<neg<<','<<pos<<','<<(neg+pos+0.L)/D<<','<<V/(D+0.L)<<','
        <<absolute/D<<','<<ledger/D<<','<<corrected/D<<','<<G<<','<<W<<','<<J<<','
        <<Wtail<<','<<Jtail<<','<<endU<<','<<big<<','<<small<<','<<rate/D<<','<<L<<std::endl;
    }
};
void measure(I m, I end, const Labels& ref) {
    Stream input,output;
    I z=m*m;
    for(I K=1;K<end;K*=2){
        long double L=sqrtl(2*logl(K+0.L))/0.76422365358922066299L;
        Group a;
        for(I k=K;k<2*K;++k) {
            const I start=z;
            check(sq(root(z))==z,"start");
            I b=0,v=0,hits=0,un=0,pend=0,last=0,N=0,twoSeen=0;
            for(I i=1;i<=2*k;++i){
                I n=k*k+i, y=z;
                int c=input.at(n);
                check(2<=c&&c<=4,"square interior");
                for(;;){
                    int seen=output.at(++z);
                    twoSeen+=(seen==2);
                    if(seen==c)break;
                    if(seen==2){ ++un; ++pend; }
                }
                if(z<(I)ref.size())check(step(ref,y,n)==z,"short step");
                I w=z-y-1;
                if(c==2){
                    ++hits;b+=w;
                    a.G=std::max(a.G,i-last);a.W=std::max(a.W,w);
                    a.J=std::max(a.J,pend);
                    if(w>4*L)a.Wtail+=w;
                    if(pend>4)a.Jtail+=pend;
                    N+=pend;pend=0;last=i;
                }else{v+=w;check(w<=7,"binary step");}
            }
            a.J=std::max(a.J,pend);a.endU+=pend;
            if(pend>4)a.Jtail+=pend;
            check(N+pend==un && twoSeen==un+hits && un<=v,"unused decomposition");
            check(z-start==2*k+b+v,"length");
            a.M+=hits;a.U+=un;a.B+=b;a.V+=v;
            a.neg+=std::max<I>(2*k-b,0);a.pos+=std::max<I>(b-2*k,0);
            a.big+=b>2*k;a.small+=b<2*k;
            a.absolute+=L*std::abs(un-hits);
            a.ledger+=fabsl(b-2*k-L*(un-hits));
            a.corrected+=fabsl(b-2*k+v-L*(un-hits));
            a.rate+=fabsl(b+v-L*un);
            I y=z;
            z=sq(root(y)+1);
            if(z<(I)ref.size())check(step(ref,y,sq(k+1))==z,"square step");
        }
        a.print(m,K,root(z),L);
    }
}
int main(int argc,char**argv) {
    I end=argc>1?std::stoll(argv[1]):4096;
    check(2<=end && end<=65536 && (end&(end-1))==0,"power of 2");
    auto ref=dynamic_labels(100000);
    auto out=std::cout.rdbuf(std::cerr.rdbuf());
    small_tests(ref);
    std::cout.rdbuf(out);
    std::cout<<std::setprecision(11)<<"m,K,R_at_2K,D,M,U,B,V,neg,pos,L1_over_D,V_over_D,half_error,raw_residual,corrected_residual,max_g,max_w,max_j,W_above_4L,U_above_4,trailing_U,blocks_pos,blocks_neg,BU_residual,L\n";
    for(I m:{2,25,43}) measure(m,end,ref);
}
