// A159629. Exhaustive cyclic prefix tests for the residue obstruction.
// The label and OEIS checks are reused from AllPhases.cpp in this folder.
#define main previous_phase_main
#include "AllPhases.cpp"
#undef main
#include <array>

// The cyclic input a has length n, target b has length n+D.
// For a fixed exact start, greedy gives the smallest end simultaneously
// for every prefix. At h extra letters the skip budget is floor((ph-s)/q).
bool starts(const Labels& a,const Labels& b,int i,int u,int s,int p,int q,int H){
    const int n=(int)a.size(), m=(int)b.size();
    int y=i+u;
    if(a[i]!=b[y])return false;
    for(int h=1;h<=H;h++){
        int last=i+u+h+(p*h-s)/q;
        ++y;
        while(y<=last && b[y%m]!=a[(i+h)%n]) ++y;
        if(y>last)return false;
    }
    return true;
}
// For each i, enumerate all solutions in u and s of
// q*u + p*(2*n-i) = residue + P*z + s,  1<=s<=p, 0<=u<=D, z>=0.
bool cover(const Labels& a,const Labels& b,int p,int q,int H,int residue){
    const int n=(int)a.size(), D=(int)b.size()-n, P=p*n-q*D;
    check(P>residue && residue>=0 && H<=n && p>0 && q>0,"invalid parameters");
    for(int i=0;i<n;i++){
        int v=p*(2*n-i)-residue;
        // t=P*z-v. The solution interval is t+1 <= q*u <= t+p.
        int z0=std::max(0,(v-p+P-1)/P);
        for(int t=P*z0-v;t<q*D;t+=P){
            int lo=std::max(0,(t+q)/q), hi=std::min(D,(t+p)/q);
            for(int u=lo;u<=hi;u++)
                if(starts(a,b,i,u,q*u-t,p,q,H))return true;
        }
    }
    return false;
}
// Independent brute force. Track every attainable final displacement
// by dynamic programming, with a fresh bound on every prefix.
bool brute(const Labels& a,const Labels& b,int p,int q,int H,int residue){
    const int n=(int)a.size(),m=(int)b.size(), D=m-n, P=p*n-q*D;
    for(int i=0;i<n;i++)for(int u=0;u<=D;u++)if(a[i]==b[i+u])
      for(int s=1;s<=p;s++){
        int w=q*u+p*(2*n-i)-s;
        if(w<0 || w%P!=residue)continue;
        std::vector<int> states={u};
        for(int j=1;j<=H && !states.empty();j++){
            std::vector<int> next;
            for(int v=u;q*v+s<=q*u+p*j;v++)
                if(a[(i+j)%n]==b[(i+j+v)%m] &&
                   std::any_of(states.begin(),states.end(),[v](int v0){return v0<=v;}))
                    next.push_back(v);
            states.swap(next);
        }
        if(!states.empty())return true;
    }
    return false;
}
Labels word(const Labels& c,int k){
    return Labels(c.begin()+k*k+1,c.begin()+(k+1)*(k+1));
}
void verify(){
    auto c=dynamic_labels(100000);
    small_tests(c);
    int count=0;
    for(int k=1;k<=22;k++)for(int r=std::max(k,2*k-3);r<=2*k+1;r++){
        auto a=word(c,k),b=word(c,r);
        for(int q:{1,3,8})for(int p:{q,q+1}){
            int P=p*2*k-q*2*(r-k);
            for(int t=0;t<P;++t)for(int H:{1,k,2*k}){
                bool t1=cover(a,b,p,q,H,t);
                check(t1==brute(a,b,p,q,H,t),"residue versus full DP");
                check(t1 || !direct(a,b),"proved necessity failed");
                count++;
            }
        }
    }
    std::cout<<"Verified "<<count<<" residue tests by independent DP.\n";
}
bool two_blocks(const Labels& a,const Labels& c,int r){
    size_t j=0;
    for(int z=(r-1)*(r-1)+1;z<(r+1)*(r+1);z++)
        if(c[z]==a[j] && ++j==a.size())return true;
    return false;
}
int main(int argc,char**argv){
    int limit=argc>1?std::stoi(argv[1]):1600;
    check(86<=limit && limit<=4400,"use 86..4400");
    verify();
    auto c=labels(1,sq(2*limit+2));
    c.insert(c.begin(),0);
    const int q=8, p=9;
    std::cout<<"Testing k=86.."<<limit<<", p="<<p<<", q="<<q
             <<", H=min(2k,12 floor(sqrt(k)))\n";
    for(int offset=-3;offset<=1;offset++){
      std::array<int,5> totals{},last{};
      std::vector<int> extra;
      for(int k=86;k<=limit;k++){
        int r=2*k+offset;
        auto a=word(c,k), b=word(c,r);
        int H=std::min(2*k,12*int(root(k)));
        int P=p*2*k-q*2*(r-k);
        bool fit=direct(a,b);
        bool slow=!two_blocks(a,c,r);
        bool zero=cover(a,b,p,q,H,0);
        bool grid=zero;
        for(int j=1;j<12 && grid;++j)grid=cover(a,b,p,q,H,P*j/12);
        bool all=grid;
        for(int j=1;j<P && all;++j)all=cover(a,b,p,q,H,j);
        check(!fit || all,"actual match failed test");
        if(all && !fit)extra.push_back(k);
        bool tests[]={slow,fit,zero,grid,all};
        for(int i=0;i<5;++i)if(tests[i]){ totals[i]++;last[i]=k; }
      }
      std::cout<<"r=2k"<<(offset<0?"":"+")<<offset<<"\n";
      const char* names[]={"two-block failure","one-block fit","residue 0","12 residues","all residues"};
      for(int i=0;i<5;i++)
        std::cout<<"  "<<names[i]<<" count="<<totals[i]<<" last="<<last[i]<<"\n";
      std::cout<<"  additional all-residue passes:";
      for(int i:extra)std::cout<<" "<<i;
      std::cout<<std::endl;
    }
}

