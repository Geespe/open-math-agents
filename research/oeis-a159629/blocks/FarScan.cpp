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

// Integer checks use raw, periodically extended ranks. R may exceed N.
struct Window {
    I E=0, absolute=0, lower2=0, mid2=0, upper2=0;
    long double within=0, base=0;
    void add(const std::vector<int>& v,const std::vector<int>& p,int R,bool audit){
        int N=v.size(), M=p.size(), h=R/2;
        check(M>0&&M<=N&&R==2*h,"rank domain");
        I e=0,a=0,lo=0,mid=0,up=0;
        int z=0;
        for(int t=0;t<R;++t)z+=v[t%N];
        for(int i=0,j=R%N;i<N;++i){
            e+=sq(z); a+=std::abs(z);
            z-=v[i]; z+=v[j]; if(++j==N)j=0;
        }
        std::vector<int> w(M+R+1);
        std::vector<I> sum(M+R+2);
        for(int i=0;i<=M+R;++i){
            w[i]=(i<M?p[i]:w[i-M]+N); sum[i+1]=sum[i]+w[i];
        }
        I sd=0;
        for(int i=0,j=0;i<M;++i){
            j=std::max(i+1,j);
            int b=w[i]+R;
            while(w[j]<b)++j;
            // [j,i+h) lies at or beyond the distance threshold.
            if(j<i+h)lo+=2*(sum[i+h]-sum[j]-I(i+h-j)*b);
            if(i+h+1<j)up+=2*(I(j-i-h-1)*b-sum[j]+sum[i+h+1]);
            mid+=std::abs(w[i+h]-b); sd+=w[i+h]-w[i];
        }
        check(sd==I(h)*N,"telescoping");
        check(e==4*(lo+mid+up)&&a==2*mid,"window identities");
        check(a>=R*std::abs(N-2*M)&&e*N>=sq(I(R)*(N-2*M)),"Cauchy");
        if(audit){
            I brute=0,tri=I(R)*N;
            for(int i=0;i<M;++i)for(int r=1;r<R;++r){
                int d=w[i+r]-w[i]-R;
                brute+=r<h?2*std::max(d,0):r==h?std::abs(d):2*std::max(-d,0);
            }
            for(int i=0;i<N;++i)for(int t=1;t<R;++t)
                tri+=2*(R-t)*v[i]*v[(i+t)%N];
            check(brute==lo+mid+up&&tri==e,"brute checks");
        }
        long double b=(long double)sq(N-2*M)/N;
        base+=b; within+=(long double)e/sq(R)-b;
        E+=e; absolute+=a; lower2+=lo; mid2+=mid; upper2+=up;
    }
};
struct Total{
    I M=0,N=0,B=0,V=0,ab=0,energy=0,far[5]={};
    Window w[4];
};
void scan(I m,I end,const Labels& ref){
    Stream input,output;
    I y=sq(m);
    const int sizes[]={2,16,128,1024};
    for(I K=1;K<end;K*=2){
        Total t;
        for(I k=K;k<2*K;++k){
            I first=y,b=0,other=0;
            std::vector<int> v,p;
            std::vector<int> prefix(2*k+1);
            check(y==sq(root(y)),"square start");
            for(int i=1;i<=2*k;++i){
                I n=k*k+i,last=y;
                int c=input.at(n),z=0;
                for(;;){
                    int seen=output.at(++y);
                    if(seen==2){
                        if(c==2)p.push_back(v.size());
                        v.push_back(c==2?-1:1); z+=v.back();
                    }
                    if(c==seen)break;
                }
                if(c==2)b+=y-last-1;else other+=y-last-1;
                if(y<(I)ref.size())check(y==step(ref,last,n),"short step");
                prefix[i]=prefix[i-1]+z;
            }
            int N=v.size(), M=p.size(), S=N-2*M;
            check(prefix.back()==S&&y-first==2*k+b+other,"ledger");
            t.N+=N;t.M+=M;t.B+=b;t.V+=other;t.ab+=std::abs(b-2*k);t.energy+=sq(S);
            for(int j=0;j<5;++j){
                int q=K*(1<<j)/8;
                I f=0;
                for(int i=q+2;i<=2*k;++i) f+=2*(prefix[i]-prefix[i-1])*prefix[i-q-1];
                if(k<=80){
                    I g=0;
                    for(int i=1;i<=2*k;++i)for(int l=1;l<=2*k;++l)
                        if(std::abs(i-l)>q)g+=(prefix[i]-prefix[i-1])*(prefix[l]-prefix[l-1]);
                    check(g==f,"ordered far pairs");
                }
                t.far[j]+=f;
            }
            for(int j=0;j<4;++j)t.w[j].add(v,p,sizes[j],k<=80);
            I old=y; y=sq(root(y)+1);
            if(y<(I)ref.size())check(y==step(ref,old,sq(k+1)),"square step");
        }
        long double L2=2*logl(K)/powl(.76422365358922066299L,2),sc=L2/(K*K*K);
        for(int j=0;j<4;++j){
            auto& w=t.w[j]; int R=sizes[j];
            std::cout<<m<<','<<K<<','<<root(y)<<','<<t.M<<','<<t.N<<','<<t.B<<','<<t.V<<','<<t.ab<<','<<t.energy;
            for(auto f:t.far)std::cout<<','<<f;
            std::cout<<','<<sc*t.energy<<','<<R<<','<<w.E<<','<<w.lower2<<','<<w.mid2<<','<<w.upper2<<','
                     <<w.absolute/(R*(long double)t.N)<<','<<w.E/(sq(R)*(long double)t.N)<<','
                     <<w.base/t.N<<','<<w.within/t.N<<std::endl;
        }
    }
}
int main(int argc,char**argv) {
    I end=argc>1?std::stoll(argv[1]):16384;
    check(2<=end && end<=65536 && (end&(end-1))==0,"power of 2");
    auto ref=dynamic_labels(100000);
    auto out=std::cout.rdbuf(std::cerr.rdbuf()); small_tests(ref); std::cout.rdbuf(out);
    std::cout<<std::setprecision(12)<<"m,K,R_at_2K,M,N,B,V,abs_B_error,total_energy,F_K8,F_K4,F_K2,F_K,F_2K,normalized_energy,window,E,twice_lower,twice_mid,twice_upper,window_L1,window_L2_squared,mean_squared,within_variance\n";
    for(I m:{2,25,43})scan(m,end,ref);
}
