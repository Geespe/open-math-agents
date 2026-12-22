"""Explore sieve weights and compare with the OEIS data. These floating-point convolutions are diagnostic only."""
import numpy as np
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 200000
N2=2*N
x=np.arange(N2+1,dtype=np.int64)
f=x.copy()
for p in range(2,int(N2**.5)+1):
    if f[p]==p:
        a=f[p*p::p]
        a[a==x[p*p::p]]=p
pr=(x>=2)&(x==f)
listed={1,2,3,4,6,16,76,181,19,31,44,64,79,86,124,139,259,269,274,314,391,404,484,499,604,619,691,709,859,1054,1129,1399,1469,1559,1574,2729,4006,5804,229,34}
skip=listed|{5,7,8,9,10,716}
def check_data():
    primes=np.nonzero(pr[:10001])[0]
    checked=0
    bad=set()
    for n,e in np.loadtxt('bfile.txt',dtype=int):
        ps=primes[:np.searchsorted(primes,n,side='right')]
        ds=np.diff(ps[pr[2*n-ps]])
        g=ds.min() if ds.size else 0
        assert g==e,(n,e,g)
        if g not in (2,4,6): bad.add(n)
        checked+=1
    assert bad==listed
    print('Matched',checked,'OEIS terms and all',len(bad),'exceptions.')
if N>=10000:check_data()
L=1<<(2*N-1).bit_length()
keep=np.array([i for i in range(1,N+1) if i not in skip])
def scan(c):
    # p=2i+1, q=2j+1, n=i+j+4. Remove p=q before dividing by 2.
    m=np.minimum(f,1000000)
    r=pr | ((x>=2)&(m**3>c*x))
    s=np.where(pr,1,-1)
    rr=(r[1:-6:2]&r[7::2]).astype(np.int64)
    u=rr*(s[1:-6:2]+s[7::2])
    v=rr*(s[1:-6:2]*s[7::2])
    def ft(x): return np.fft.rfft(x,L)
    def conv(a,b):
        z=np.fft.irfft(ft(a)*ft(b),L)[:N-3]
        ans=np.zeros(N+1,dtype=np.int64)
        ans[4:]=np.rint(z).astype(np.int64)
        nd=len(ans[4::2])
        ans[4::2]-=a[:nd]*b[:nd]
        return ans
    R=conv(rr,rr)//2
    S=conv(u,rr)
    T=conv(u,v)
    assert ((S+T)%8==0).all()
    def desc(x):
        bad=keep[x[keep]]
        return str(len(bad))+' (last '+str(bad[-1])+')' if bad.size else '-'
    print('c',c,'zero',desc(R<=0),'nonpos',desc(S+T<=0),'lower',desc(2*S<=R),'triple',desc(2*T< -R),'min S/R %.4f min T/R %.4f'%(np.min(S[keep]/np.maximum(1,R[keep])),np.min(T[keep]/np.maximum(1,R[keep]))),'last',R[N],S[N],T[N])
for c in map(int,sys.argv[2:] or [1,2,4,8,16,32,64,125,216,343,512,1000]): scan(c)
