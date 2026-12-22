"""Integer checks for A177356. Run with Python 3.10 or newer."""
from collections import defaultdict
from itertools import product

def orbit(b, m, x, p):
    a = w = 0
    for i in range(1, p+1):
        d, x = divmod(b*x, m+i)
        w, a = b*(w+a), b*a+d
    return x,a,w

def check():
    count = pairs = repeats = 0
    for b,N,x in product(range(2,9), [8,32,128,512], [1,3,6]):
        states = [(m,x,0,0) for m in range(N,2*N+1)]
        for p in range(1,27):
            buckets = defaultdict(list)
            for j,(n,y,a,w) in enumerate(states):
                d,y = divmod(b*y,n+p)
                w,a = b*(w+a), b*a+d
                assert w == sum(b**k*(a//b**k) for k in range(1,p+1))
                assert x*b**p + w == (n+p)*a+y and a<b**p
                states[j] = n,y,a,w
                if y < x*b**p: buckets[y].append((n,a,w))
                count += 1
            for y,rows in buckets.items():
                Q = (x*b**p-y)//N
                assert rows[0][1] <= Q
                seen = {}
                for v,z in zip(rows[::p+1],rows[p+1::p+1]):
                    n,a,w = v
                    m,c,l = z
                    r,d,e = m-n,a-c,w-l
                    assert r>p and d>0 and e>=0 and (n+p)*d == r*c + e
                    if (r,d) in seen:
                        assert (n-seen[r,d])*d <= e
                        repeats += 1
                    else: seen[r,d] = n
                    pairs += 1
    print(count, 'individual updates,',pairs,'selected pairs,',repeats,'repeated gap pairs')
    # A genuine collision of the pair (gap in rows, drop in quotient code).
    b,p,x = 4,10,42382369
    rows = [84756652,84760370,84764250,84767968]
    vals = [orbit(b,n,x,p) for n in rows]
    assert vals == [(1035476,524338,4718688), (1035476,524315,4718632),
                    (1035476,524291,4718592), (1035476,524268,4369036)]
    for i in (0,2):
        assert rows[i+1]-rows[i] == 3718
        assert vals[i][1]-vals[i+1][1] == 23
    assert (rows[2]-rows[0])*23 <= vals[2][2]-vals[3][2]
    print('Repeated pair verified at offsets', rows)
    print('N, p, count of offsets hitting by p in [N,2N] for b=2 and x=1')
    for k in range(5,17):
        N,p=1<<k,3*k
        print(N,p,sum(orbit(2,m,1,p)[0]==0 for m in range(N,2*N+1)))
if __name__ == '__main__': check()
