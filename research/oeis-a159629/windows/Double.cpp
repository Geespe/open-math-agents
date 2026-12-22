// Exact evaluation of Double.lean's predicate DoubleWindow.
// Reuse the segmented least-square labels from AllPhases.cpp.
#define main previous_phase_main
#include "AllPhases.cpp"
#undef main

bool doubleWindow(const Labels &a,const Labels &b,int q,int t){
    const int n=(int)a.size(),D=(int)b.size()-n;
    for(int i=0;i+q<n;i++)for(int e:{0,1}){
        int u=i+i/q+e-t;
        if(u<0 || u>D || a[i]!=b[i+u])continue;
        int v=u;
        bool ok=true;
        for(int j=1;j<=q;++j){
            int cap=std::min(D,u+j);
            while(v<=cap && b[i+j+v]!=a[i+j])++v;
            if(v>cap){ok=false;break;}
        }
        if(ok)return true;
    }
    return false;
}
int main(int argc,char**argv){
    const int K=argc>1?std::stoi(argv[1]):4000;
    check(K>=381 && K<=30000,"range");
    int pass=0,one=0,firstFail=0,last=0,total=0,fit=0;
    for(I lo=16;lo<=K;lo+=32){
        I hi=std::min<I>(K,lo+31), low=sq(2*lo+1);
        auto x=labels(sq(lo),sq(hi+1)),y=labels(low,sq(2*hi+2));
        for(int k=int(lo);k<=hi;++k){
            auto ax=x.begin()+sq(k)-sq(lo)+1;
            auto by=y.begin()+sq(2*k+1)-low+1;
            Labels a(ax,ax+2*k),b(by,by+4*k+2);
            int q=int(root(k));
            bool ok=true;
            for(int t=0;t<=q-4 && ok;++t){
                ok=doubleWindow(a,b,q,t);
                if(t==0 && k>=381 && ok)one++;
            }
            bool full=direct(a,b);
            check(!full || ok,"necessity failed");
            if(k>=381){
                total++;fit+=full;
                if(ok){pass++;last=k;}
                else if(!firstFail)firstFail=k;
            }
        }
    }
    std::cout<<"Range 381.."<<K<<", q=floor(sqrt(k)).\n";
    std::cout<<"Full one-block fits: "<<fit<<"/"<<total<<".\n";
    std::cout<<"t=0 passed: "<<one<<". All q-3 tests passed: "<<pass<<".\n";
    std::cout<<"First failure: "<<firstFail<<". Last passing root: "<<last<<" (0 if absent).\n";
}

