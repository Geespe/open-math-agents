from math import isqrt
n=5288905169
pmax=328061
s=bytearray([1])*(pmax+7)
s[0:2]=bytes(2)
for x in range(2,isqrt(len(s)-1)+1):
    if s[x]: s[x*x::x]=bytes((len(s)-1-x*x)//x+1)
ps=[i for i,b in enumerate(s) if b]
def prime(x):
    for d in ps:
        if d*d>x:return True
        if x%d==0:return False
    raise ArithmeticError()
for p in ps:
    if p>pmax: raise AssertionError('no witness')
    q=2*n-p-6
    if s[p+6] and prime(q) and prime(q+6):
        print('independent trial division: n =',n,'first gap-6 tuple:',p,p+6,q,q+6)
        assert p==pmax and p+6<=q and p+q+6==2*n
        break
else:raise AssertionError('no witness')
