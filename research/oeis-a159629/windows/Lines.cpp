// Tests for Along in Lines.lean. Use AllPhases.cpp for the existing
// segmented label generator and independent small-case checks.
#define main previous_phase_main
#include "AllPhases.cpp"
#undef main
#include <array>

// Unwrapped level b. An actual packing gives a last i with
// q*u >= p*i-b+1. Every subsequent u' obeys q*u' <= p*(i+h)-b.
// H counts additional letters. Stop at the end of the source block.
bool lineTest(const Labels& a,const Labels& b,int p,int q,int H,int level){
    int n=(int)a.size(),D=(int)b.size()-n,P=p*n-q*D;
    check(1<=level && level<=P,"bad horizon");
    // The smallest possible u that matches gives the best chance of
    // success at a fixed i. Enumerating all candidates is also exact.
    for(int i=(level-1)/p;i<=n-1;i++){
        int t=p*i-level;
        if(t+1>q*D)break;
        for(int u=std::max(0,(t+q)/q);u<=D && q*u<=t+p;u++){
            int v=u;
            if(a[i]!=b[i+u])continue;
            bool ok=true;
            for(int h=1;h<=H && h+i<n;h++){
                int cap=std::min(D,(t+p*h)/q);
                while(v<=cap && b[i+h+v]!=a[i+h])v++;
                if(v>cap){ok=false;break;}
            }
            if(ok)return true;
        }
    }
    return false;
}

// Independent exhaustive propagation of all possible displacements.
// No greedy choice and no division to locate candidate starts.
bool bruteLine(const Labels& a,const Labels& b,int p,int q,int H,int level){
    int n=(int)a.size(),D=(int)b.size()-n;
    for(int i=0;i<n;i++){
        std::vector<int> s;
        for(int u=0;u<=D;u++)
            if(p*i<q*u+level && q*u+level<=p*(i+1) && a[i]==b[i+u])
                s.push_back(u);
        for(int h=1;h<=H && h+i<n && !s.empty();h++){
            std::vector<int> t;
            for(int v=0;v<=D;v++)
                if(q*v+level<=p*(i+h) && a[i+h]==b[i+h+v] &&
                   std::any_of(s.begin(),s.end(),[v](int u){return u<=v;}))
                    t.push_back(v);
            s.swap(t);
        }
        if(!s.empty())return true;
    }
    return false;
}
void verifyLines(){
    auto c=dynamic_labels(100000);
    small_tests(c);
    test_certificates();
    int count=0;
    for(int k=1;k<=30;k++)for(int r=std::max(k,2*k-3);r<=2*k+1;r++){
        Labels a(c.begin()+k*k+1,c.begin()+(k+1)*(k+1));
        Labels b(c.begin()+r*r+1,c.begin()+(r+1)*(r+1));
        bool fit=direct(a,b);
        for(int q:{1,2,4,8})for(int level=1;level<=2*k*(q+1)-2*q*(r-k);++level)
          for(int H:{0,1,k,2*k}){
            bool ok=lineTest(a,b,q+1,q,H,level);
            check(ok==bruteLine(a,b,q+1,q,H,level),"boundary versus DP");
            check(!fit || ok,"proved necessity failed");
            ++count;
          }
    }
    std::cout<<"Verified "<<count<<" affine tests by exhaustive DP.\n";
}
int main(int argc,char**argv){
    const int K=argc>1?std::stoi(argv[1]):20000;
    check(381<=K && K<=100000,"use 381..100000");
    verifyLines();
    std::array<int,9> pass{},last{};
    std::vector<int> extras;
    std::cout<<"k=381.."<<K<<"  r=2k+1  q=floor(log2 k)  H=12 floor(sqrt k)\n";
    for(I lo=381;lo<=K;lo+=32){
        I hi=std::min<I>(K,lo+31), low=sq(2*lo+1);
        auto x=labels(sq(lo),sq(hi+1)), y=labels(low,sq(2*hi+2));
        for(int k=int(lo);k<=hi;++k){
            auto ax=x.begin()+sq(k)-sq(lo)+1;
            auto by=y.begin()+sq(2*k+1)-low+1;
            Labels a(ax,ax+2*k), b(by,by+4*k+2);
            int q=0;
            while((1<<(q+1))<=k)q++;
            int P=2*k-2*q,H=12*int(root(k));
            bool fit=direct(a,b);
            if(fit){pass[0]++;last[0]=k;}
            int j=0;
            while(j<8 && lineTest(a,b,q+1,q,H,1+(P-1)*j/8)){
                j++;pass[j]++;last[j]=k;
            }
            if(j==8)extras.push_back(k);
            check(!fit || j==8,"full match failed an affine test");
        }
    }
    std::cout<<"Full matches: "<<pass[0]<<"\n";
    std::cout<<"Intercept b_j = 1 + floor((P-1)*j/8), j=0..7, P=2k-2q\n";
    for(int i=1;i<=8;i++)
      std::cout<<"First "<<i<<" tests passed: "<<pass[i]<<"; last k = "<<last[i]<<" (0 if none)\n";
    std::cout<<"All eight:";
    for(int k:extras)std::cout<<" "<<k;
    std::cout<<std::endl;
}

