#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
// Exact integer convolution. All coefficients before diagonal removal have absolute
// value <= 2*N, less than half the modulus. P-1 is divisible by 2^23.
constexpr int P=998244353;
int mul(int a,int b){return int(1LL*a*b%P);}
int power(int a,int e){int r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
int mod(int x){return x<0?x+P:(x>=P?x-P:x);}
void ntt(vector<int>& a,bool inv){
 int l=(int)a.size();
 for(int i=1,j=0;i<l;i++){
   int k=l>>1;for(;j&k;k>>=1)j^=k;j^=k;if(i<j)swap(a[i],a[j]);
 }
 for(int len=2;len<=l;len*=2){
   int w=power(3,(P-1)/len); if(inv)w=power(w,P-2);
   for(int i=0;i<l;i+=len){
     for(int j=0,z=1;j<len/2;j++,z=mul(z,w)){
       int u=a[i+j],v=mul(a[i+j+len/2],z);
       a[i+j]=mod(u+v);a[i+j+len/2]=mod(u-v);
     }
   }
 }
 if(inv){int z=power(l,P-2);for(int& x:a){x=mul(x,z);if(x>P/2)x-=P;}}
}
int main(int argc,char**argv){
 int N=argc>1?stoi(argv[1]):1000000,c=argc>2?stoi(argv[2]):64;
 assert(2501<=N&&N<=4194304&&c>0&&c<=1024);
 int L=1;while(L<2*N)L*=2;
 vector<int> f(2*N+1);
 for(int i=2;i<=2*N;++i)if(!f[i]){
   f[i]=i;if(i<=2*N/i)for(int j=i*i;j<=2*N;j+=i)if(!f[j])f[j]=i;
 }
 auto sign=[&](int x){
   if(x<=1)return 0;
   if(f[x]==x)return 1;
   return (1LL*f[x]*f[x]*f[x]>1LL*c*x)?-1:0;
 };
 // Both starts are odd since an even start would force its translate composite.
 // p=2i+1, q=2j+1, i+j=n-4. Keep r_i, u_i, v_i for the two signs at p.
 vector<int> r(L),u(L),v(L),diag(N+1);
 for(int i=0;i<=N-4;i++){
   int a=sign(2*i+1),b=sign(2*i+7);
   if(!a||!b)continue;
   r[i]=1;u[i]=mod(a+b);v[i]=mod(a*b);
   if(2*i+4<=N)diag[2*i+4]=3+a+b;
 }
 ntt(r,false);ntt(u,false);ntt(v,false);
 for(int i=0;i<L;i++){
   v[i]=mul(u[i],v[i]);u[i]=mul(u[i],r[i]);r[i]=mul(r[i],r[i]);
 }
 ntt(r,true);ntt(u,true);ntt(v,true);
 vector<bool> skip(N+1);
 for(int n:{1,2,3,4,6,16,76,181,19,31,44,64,79,86,124,139,259,269,274,314,391,404,484,499,604,619,691,709,859,1054,1129,1399,1469,1559,1574,2729,4006,5804,229,34,5,7,8,9,10,716})if(n<=N)skip[n]=true;
 long long count=0,fail1=0,fail3=0,failBoth=0; int last=0;
 array<int,3> worst1{5,1,0},worst3{5,1,0};
 for(int n=5;n<=N;++n){
   if(skip[n])continue;
   ++count;int D=diag[n],R=r[n-4]-(D>0),S=u[n-4]-(D?D-3:0),T=v[n-4]-(D?D-3:0);
   assert(R>=0&&R%2==0&&(S+T)%8==0);R/=2;
   assert(abs(S)<=4*R&&abs(T)<=4*R);
   if(n<=5000||n%65537==0){
     array<int,5> h{};
     for(int p=2;p<n-3;p++){
       int q=2*n-6-p,a=sign(p),b=sign(p+6),d=sign(q),e=sign(q+6);
       if(a&&b&&d&&e)h[(4-a-b-d-e)/2]++;
     }
     assert(R==h[0]+h[1]+h[2]+h[3]+h[4]);
     assert(S==4*h[0]+2*h[1]-2*h[3]-4*h[4]);
     assert(T==4*h[0]-2*h[1]+2*h[3]-4*h[4]);
     if(n==2501){cout<<"n=2501 histogram";for(int x:h)cout<<" "<<x;cout<<" R="<<R<<" S="<<S<<" T="<<T<<"\n";}
   }
   if(2*S<=R)fail1++;
   if(2*T< -R)fail3++;
   if(S+T<=0){failBoth++;last=n;}
   if(1LL*S*worst1[1]<1LL*R*worst1[0])worst1={S,R,n};
   if(1LL*T*worst3[1]<1LL*R*worst3[0])worst3={T,R,n};
 }
 cout<<"c="<<c<<" limit="<<N<<" tested="<<count<<" fails H1="<<fail1<<" H2="<<fail3<<" S+T<=0="<<failBoth<<" last="<<last<<"\n";
 for(auto w:{worst1,worst3})cout<<"minimum ratio "<<w[0]<<"/"<<w[1]<<" n="<<w[2]<<"\n";
}
