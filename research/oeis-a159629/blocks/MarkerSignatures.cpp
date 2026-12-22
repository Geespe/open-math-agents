// g++ -O3 -std=c++17 MarkerSignatures.cpp -o MarkerSignatures
// Exhaustive upper set of the possible label words, no sampling.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

struct Word { int residue; string w; };
vector<Word> words(int H, int Q) {
    assert(H<Q && Q>0);
    int check=Q;
    while (check%4==0) check/=4;
    assert(check==1);
    set<int> sq;
    for (long long x=0; x<2*Q; ++x) sq.insert(x*x%(2*Q));
    vector<bool> mark(H+1);
    for (int i=1;i*i<=H;++i) mark[i*i]=true;
    vector<Word> ans;
    for (int x:sq) {
        string w(H+1,'?');
        int hole=0;
        for (int i=1;i<=H;++i) {
            if (mark[i]) { w[i]='2'; continue; }
            int n=x+i;
            if (n%Q==0) {
                assert(!hole); hole=i; w[i]='3'; continue;
            }
            while(n%4==0) n/=4;
            w[i]=(n%8==7 ? '4' : '3');
        }
        ans.push_back({x,w});
        if (hole) { w[hole]='4'; ans.push_back({x,w}); }
    }
    return ans;
}
void run(int J,int Q,int T) {
    auto A=words(J*J,Q), B=words(T-1,T);
    cout<<"J="<<J<<", Q_in="<<Q<<", Q_out="<<T
        <<", words="<<A.size()<<" x "<<B.size()<<endl;
    // Lexicographic neighbours suffice. Every common prefix forms a single interval.
    using Row=pair<vector<int>,int>;
    vector<Row> data;
    for(auto &b:B) data.push_back({vector<int>(J),b.residue});
    vector<int> bits(J,30), hi(J);
    for(auto &a:A) {
        for(size_t l=0;l<B.size();++l) {
            auto &b=B[l];
            int p=0,j=0;
            auto &row=data[l];
            row.second=b.residue;
            for(int i=1;i<=J*J;++i) {
                char z=a.w[i];
                int last=p;
                do { ++p; if(p>=T) { cerr<<"Increase Q_out"<<endl; exit(1); } }
                while(b.w[p]!=z);
                if(z=='2') {
                    row.first[j]=p-last-1;
                    hi[j]=max(hi[j],p);
                    ++j;
                }
            }
            assert(j==J);
        }
        sort(data.begin(),data.end());
        for(size_t i=1;i<data.size();++i) {
            int d=abs(data[i-1].second-data[i].second);
            if (!d) continue;
            int b=0; while(d%2==0) { d/=2; ++b; }
            for (int j=0;j<J && data[i-1].first[j]==data[i].first[j];++j)
                bits[j]=min(bits[j],b);
        }
    }
    for (int j=0;j<J;++j) if(!j || bits[j]!=bits[j-1] || j==J-1)
        cout<<j+1<<" requests, max offset "<<hi[j]<<", guaranteed bits "<<bits[j]<<endl;
}
int main() { run(8,256,256); run(31,1024,4096); }
