
def trial(b,M,x,L):
    n=M
    out=[]
    y=x
    A=0
    for j in range(2*L+1 if b%2 else L+1):
        d,y=divmod(b*y,n+1)
        n+=1
        out.append(d)
        if j<L: A=A*b+d
        if j==L-1 and y:
            assert 2*(b-1)*x==b*(A+1)
        if not y: return None
    return max(next(i for i,d in enumerate(out,1) if 2*d<(b-1)),next(i for i,d in enumerate(out,1) if 2*d>(b-1))),out
num=pos=0
for b in range(3,71):
    for L in range(2,17,2):
        M,r=divmod(b*(b**L-1),2*(b-1))
        if r or M>400000: continue
        best=(0,0,[])
        # Every possible entrance state at a positive time
        seeds={b*x%M for x in range(M-1)}
        for x in sorted(seeds):
            num+=1
            rr=trial(b,M,x,L)
            if rr is None:continue
            pos+=1
            k,out=rr
            assert k <= (2*L+1 if b%2 else L+1)
            if k>best[0]:best=(k,x,out)
        if b in [3,4,5,6,7,8,9,10] or best[0]==L+1 and b%2==0: print(b,L,M,best)
print('total, positive',num,pos)

