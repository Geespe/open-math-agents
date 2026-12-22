#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cassert>
#include <vector>
#include <numeric>
using namespace std;
using l=long long;
using z=__int128;
l pw(l a,int b,l p){l t=1;for(;b;b>>=1,a=a*a%p) if(b&1)t=t*a%p;return t;}
l mod(z x,l p){l r=x%p;return r<0?r+p:r;}
const int M=2*3*5*7*11*13*17;
bool square[M];
int main(int argc,char**argv){
 int end=argc>1?atoi(argv[1]):1680000;
 assert(2<=end&&end<=1680000);
 for(l r=0;r<M;r++)square[r*r%M]=true;
 vector<int> fac(end+2);
 for(int p=29;p<=end+1;p+=14) if(!fac[p]){
  bool prime=true;
  for(int i=2;i*i<=p;i++)if(p%i==0){prime=false;break;}
  if(prime)for(int j=p;j<=end+1;j+=p)fac[j]=p;
 }
 l cases=0,roots=0,found=0,checks=0;
 #pragma omp parallel for schedule(dynamic,1000) reduction(+:cases,roots,found,checks)
 for(int nn=2;nn<=end;nn++){
  l n=nn,r=n+1,h=n*n,w=h*n;
  z P[7]={1};for(int i=1;i<=6;i++)P[i]=-P[i-1]*n;
  z F=0;for(z b:P)F+=b;
  bool ram=r%7==0;
  z q=ram?F/7:F;
  // All eligible residues a. The original divisibility forces a = -1 on the 7-part.
  vector<l> A={r-1}; l u=r;
  while(fac[u]){
   int p=fac[u]; l e=1;
   while(u%p==0){u/=p;e*=p;}
   l y=2; for(;pw(y,(e/p)*((p-1)/7),e)==1;y++);
   l omega=pw(y,(e/p)*((p-1)/7),e);
   assert(omega!=1&&pw(omega,7,e)==1);
   l L=r/e, idem=L*pw(L,e-e/p-1,e);
   int s=A.size();
   for(l b=omega;b!=1;b=b*omega%e){
    for(int c=0;c<s;c++) A.push_back(mod(A[c]+(1-b)*idem,r));
   }
  }
  roots+=A.size();
  auto divr=[&](z v)->z{
   // q = 1 or 7 modulo r.  Divide by r modulo q, keeping products small.
   l a=mod(-v,r);
   if(!ram) {while(a%7)a+=r;a/=7;}
   z t=v/r+(q/r)*a+(v%r+(q%r)*a)/r;
   t%=q;if(t<0)t+=q;
   return t;
  };
  for(l a:A){
   assert(pw(a,7,r)==r-1);
   z b[7];
   for(int i=0;i<7;i++) b[i]=divr(-P[i]-a);
   l T=(w-1-a)/r;
   for(int i=0;i<=5;i++)for(int j=i+1;j<=6;j++){
    cases++;
    z C=(b[i]+b[j])%q;
    // Euclidean remainders alpha = beta*C mod q.
    z pre=q,alpha=C;
    l old=0,beta=1;
    while(alpha>q/h){
     l f=pre/alpha;
     pre-=f*alpha;swap(pre,alpha);
     old-=f*beta;swap(old,beta);
    }
    if(beta<0)beta=-beta,alpha=-alpha;
    assert(beta>0&&beta<=h);
    // beta*b[i]*b[j] = (beta*((-n)^(i+j)-a^2)-a*alpha*r)/r^2 (mod q)
    int s=(i+j)%7;
    z v;
    if(s<5)v=beta*P[s];
    if(s==5)v=(beta%n)*P[5]-(beta/n)*(P[6]%q);
    if(s==6){
     // P[6] = -sum(P[0..5]) mod q
     v=-(beta%n)*P[5]+(beta/n)*(P[6]%q);
     for(int d=0;d<=4;d++)v-=beta*P[d];
    }
    z B=divr(divr(v-z(beta)*a*a-alpha*a*r));
    // beta*t^2-alpha*t+B is a multiple of q, 0 <= t <= T.
    z hi=beta*z(T)*T+(alpha<0?-alpha*T:0)+B,lo=B-(alpha>0?alpha*T:0);
    z start=lo/q; if(start*q<lo)start++;
    l ma=mod(alpha,M),mb=mod(B-start*q,M),mq=mod(q,M);
    for(z c=B-start*q;c>=B-hi;c-=q,mb=(mb-mq+M)%M){
     if(!square[mod(z(ma)*ma-4*z(beta%M)*mb,M)])continue;
     auto y=[&](l t){return (z(beta)*t-alpha)*t+c;};
     l peak=alpha<0?0:min<z>(T,alpha/(2*beta));
     if(peak<T&&y(peak+1)<y(peak))peak++;
     if(y(peak)>0)continue;
     checks++;
     for(int side=0;side<=1;side++){
      l L=side?peak:0,U=side?T:peak;
      while(L<U){
       l mid=(L+U)/2;
       if((side?y(mid):-y(mid))>=0)U=mid;else L=mid+1;
      }
      l m=L*r+a;
      if(y(L)==0&&n<m&&m<w){
       // The small quadratic is necessary only. Recheck the pair in Python.
       printf("candidate %lld %lld %d %d\n",n,m,i,j);
       found++;
      }
     }
    }
   }
  }
 }
 printf("end %d roots %lld pairs %lld checks %lld candidates %lld\n",end,roots,cases,checks,found);
}
