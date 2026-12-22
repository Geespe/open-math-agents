// g++ -std=c++17 -O3 ReverseCheck.cpp -o ReverseCheck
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


// The backward scan for every cap is checked against a forward scan
// on each side of its inferred seed boundary. Endpoints are roots.
I inverse_step(const Labels& c,I k,I s){
    I p=sq(s);
    for(I i=sq(k+1)-1;i>=sq(k);--i) {
        do {--p;} while(p>0 && c[p]!=c[i]);
        check(p>=i,"failed reverse comparison with identity");
    }
    I r=root(p);
    check(sq(r)==p && r<s,"inverse failed at a square");
    return r;
}

bool forward(const Labels& c,I m,I H,I limit) {
    I t=sq(m);
    for(I i=2;i<=sq(H);++i) {
        do {if(++t>sq(limit))return false;} while(c[t]!=c[i]);
    }
    return true;
}

// Return 1 when W_k fits in W_r, 2 when it needs the next
// block too, 3 if neither suffices. Interior requests never use
// the square between the two output blocks.
int blocks(const Labels& c,I k,I r) {
    I p=sq(r);
    for(I i=sq(k)+1;i<sq(k+1);++i){
        do {if(++p>=sq(r+2))return 3;} while(c[p]!=c[i]);
    }
    return p<sq(r+1)?1:2;
}

int main(int argc,char **argv)try{
    I H=argc>1?std::stoll(argv[1]):4096;
    check(160<=H && H<=4400,"choose a horizon between 160 and 4400");
    constexpr int low=-4, high=16;
    auto c=labels(1,sq(2*H+high));
    c.insert(c.begin(),0);
    auto ref=dynamic_labels(100000);
    check(std::equal(ref.begin(),ref.end(),c.begin()),"minimum-square recurrence mismatch");
    std::cout<<"Square input horizon "<<H<<"^2 = "<<sq(H)<<"\n"
             <<"Labels checked by minimum-square recurrence through 100000.\n"
             <<"d  max_seed_for_cap_2H+d  last_step_not_two  one_block_count  last_one  longer_than_two_count\n";
    std::vector<std::vector<int>> rows(high+1,std::vector<int>(H));
    const I start=141;
    I lastAny=0;
    check(forward(c,2,start,2*start+low) && !forward(c,2,start,2*start+low-1),"base at start");
    check(forward(c,2,H,2*H+low) && !forward(c,2,H,2*H+low-1),"base at horizon");
    check(!forward(c,2,140,2*140+low-1),"base below strip");
    std::vector<I> cuts;
    bool agree=true;
    for(int d=low;d<=high;++d) {
        I s=2*H+d;
        for(I k=H-1;k>=1;--k) s=inverse_step(c,k,s);
        check(forward(c,s,H,2*H+d) && !forward(c,s+1,H,2*H+d),"wrong cap cutoff");
        cuts.push_back(s);
        I u=2*start+d;
        for(I k=start-1;k>=1;--k)u=inverse_step(c,k,u);
        check(forward(c,u,start,2*start+d) && !forward(c,u+1,start,2*start+d),"wrong early boundary");
        agree=agree && (u==s);
        I last=0,ones=0,twosMissed=0,lastOne=0;
        for(I k=std::max<I>(1,-d);k<H;++k){
            I r=2*k+d;
            int a=blocks(c,k,r);
            if(k<=140){
                check((a==1)==(inverse_step(ref,k,r+1)>=r),"one-block inverse mismatch");
                check((a<=2)==(inverse_step(ref,k,r+2)>=r),"two-block inverse mismatch");
            }
            if(d>=0)rows[d][k]=a;
            if(a==1){++ones;lastOne=k;}
            if(a==3)++twosMissed;
            if(a!=2)last=k;
        }
        lastAny=std::max(lastAny,last);
        std::cout<<d<<" "<<s<<" "<<last<<" "<<ones<<" "<<lastOne<<" "<<twosMissed<<"\n";
    }
    std::cout<<"For all tested offsets every transition takes exactly two blocks from k="
             <<lastAny+1<<" through "<<H-1<<".\n"
             <<"d  completed_passages  last_i  last_j\n";
    for(int d=1;d<high;++d){
        I start=0,pairs=0,last_i=0,last_j=0;
        for(I j=1;j<H;++j){
            if(rows[d][j]==1 && start){++pairs;last_i=start;last_j=j;}
            if(rows[d+1][j]==1)start=j;
            else if(rows[d][j]!=2)start=0;
        }
        std::cout<<d<<" "<<pairs<<" "<<last_i<<" "<<last_j<<"\n";
    }
    if(lastAny<start && agree){
        std::cout<<"Constant root offsets for k="<<start<<" through "<<H<<" inclusive.\n";
        I first=2;
        for(int d=low;d<=high;++d) {
            I end=cuts[d-low];
            if(first<=end)std::cout<<first<<".."<<end<<" offset "<<d<<"\n";
            first=end+1;
        }
    }
    std::cout<<"Checked all cap boundaries by forward scans, plus inverse block tests through k=140.\n";
    return 0;
} catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
