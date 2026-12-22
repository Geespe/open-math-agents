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

void track(I m,I last, const Labels& ref){
    Stream src,dst;
    I y=m*m, used=0, next=10, maxn=0, maxfull=0, equal=0, equalfull=0;
    I skip[5]={};
    std::cout<<"m n S B1 B2 B34 hits2 B2+hits2\n";
    for (I n=2;n<=last;++n){
        int c=src.at(n);
        I x=y;
        do{ ++y; }while(dst.at(y)!=c);
        if(y<(I)ref.size()) check(y==step(ref,x,n),"greedy step");
        skip[c]+=y-x-1;
        used+=c==2;
        check(y==m*m+n-1+skip[1]+skip[2]+skip[3]+skip[4],"accounting");
        if(skip[2]>=n) maxn=n;
        if(skip[2]+used>=n) maxfull=n;
        if(skip[2]==n) equal=n;
        if(skip[2]+used==n) equalfull=n;
        if(n==last || n==next || (n<=12 && m==2)){
            std::cout<<m<<" "<<n<<" "<<y<<" "<<skip[1]<<" "<<skip[2]<<" "
                     <<skip[3]+skip[4]<<" "<<used<<" "<<skip[2]+used<<"\n";
            if(n==next) next*=10;
        }
    }
    std::cout<<"last n with B2>=n, B2=n, B2+hits2>=n, B2+hits2=n (0 means none): "
             <<maxn<<" "<<equal<<" "<<maxfull<<" "<<equalfull<<std::endl;
}

void blocks(I K, const Labels& ref){
    Stream src,dst,base;
    I failsByW=0,lastByW=0;
    I fits=0,atleast=0,equal=0,low=0,lasteq=0,lastge=0,lg=0;
    I minb=0,maxb=0,mink=0,maxk=0,gefull=0,lastfull=0;
    std::cout<<"k hits2 target2 B2 B34 E fits B2+hits2 threshold\n";
    for(I k=1;k<=K;++k){
        I a=k*k,b=sq(2*k+1),y=b,len=2*k,nb=0,nt=0,w=0,v=0,e=0;
        for(I i=1;i<=len;++i){
            int c=src.at(a+i);
            I x=y;
            while(dst.at(++y)!=c) e+=(c!=2 && dst.at(y)!=2);
            nb+=c==2;
            (c==2?w:v)+=y-x-1;
            if(y<(I)ref.size()) check(y==step(ref,x,a+i),"block step");
        }
        for(I j=1;j<=2*len+2;++j) nt+=base.at(b+j)==2;
        bool ok=(y<=b+2*len+2);
        check(y-b==len+w+v,"block sum");
        I bound=len+2+nb-nt;
        check((w+e<=bound)==ok,"rank equivalence");
        check(w+len<=sq(nb+root(16*k-1)+1),"quadratic window");
        if(w>bound){++failsByW;lastByW=k;}
        if(ok) {
            ++fits;
            check(w+std::max<I>(nt-nb,0)<=len+2,"mark budget");
        }
        if(w>=len) {++atleast; lastge=k;}
        if(w==len) {++equal;lasteq=k;}
        if(w+nb>=len) {++gefull; lastfull=k;}
        if(v<=2) {++low;lg=k;}
        if(k==1 || w*mink<minb*k) {minb=w;mink=k;}
        if(k==1 || w*maxk>=maxb*k) {maxb=w;maxk=k;}
        if(ok || k<=12 || k==97 || k==100 || k==1000 || k==10000 || k==K)
            std::cout<<k<<" "<<nb<<" "<<nt<<" "<<w<<" "<<v<<" "<<e<<" "<<ok<<" "<<w+nb<<" "<<bound<<"\n";
        if((k&(k-1))==0 || k==K){
            std::cout<<"through "<<k<<" batch min/max B2/(2k): "<<minb<<"/"<<2*mink<<" "<<maxb<<"/"<<2*maxk
                     <<", cumulative count and last k for B2>=2k, B2=2k, B2+hits2>=2k, B34<=2: "
                     <<atleast<<" "<<lastge<<" "<<equal<<" "<<lasteq<<" "<<gefull<<" "<<lastfull<<" "<<low<<" "<<lg<<std::endl;
            minb=(I)1e10; mink=1; maxb=0; maxk=1;
        }
    }
    std::cout<<"fits: "<<fits<<" failures by W alone: "<<failsByW<<" last k: "<<lastByW<<std::endl;
}
int main(int argc,char** argv){
    I last=argc>1?std::stoll(argv[1]):1000000;
    I K=argc>2?std::stoll(argv[2]):1000;
    check(2<=last && last<=10000000000LL && 1<=K && K<=150000,"range");
    auto ref=dynamic_labels(100000);
    small_tests(ref);
    for(int m:{2,25,43}) track(m,last,ref);
    blocks(K,ref);
}
