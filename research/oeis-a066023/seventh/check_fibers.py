"""Check the finite computations for degrees six and seven, with no dependencies."""
from itertools import product
from collections import Counter
from math import comb

def label_check():
    # Inputs are numbered using powers of a fixed primitive root.
    for d in (6, 7):
        for a, b, c in product(range(7), repeat=3):
            if d == 6 and c:
                continue
            ys = [(i+a+b*pow(i,-1,7)+c*pow(i,-2,7)) % 7 for i in range(1,7)]
            for r in ([None] if d == 6 else range(7)):
                labels = Counter(ys + ([] if r is None else [r]))
                if not all(labels[i] == 1 for i in range(3,7)):
                    continue
                if not c:
                    assert b == 0
                    continue
                # For nonzero cubic coefficient, the Fourier coefficients
                # all have valuation -4 and the same leading residue.
                for i in range(1,7):
                    for j in range(7):
                        exps = [(i+(a-j)*u+b*pow(i,-1,7)*u**2
                                 +c*pow(i,-2,7)*u**3)%7 for u in range(7)]
                        first = [sum(comb(x, k) for x in exps)%7 for k in range(3)]
                        assert first == [0, 0, (-c*c*pow(i,-4,7)*4)%7]

def mul(P, Q, k):
    R = Counter()
    for i, v in P.items():
        for j, z in Q.items():
            R[(i+j)%k] += v*z
    return {i:v%7 for i,v in R.items() if v%7}

def interp(k, w):
    # Coefficients in Z/7 of binomial(T^(7w),r) mod T^(7k)-1.
    out = [{0:1}]
    for j in range(1,4):
        P = mul(out[-1],{7*w:1,0:1-j},7*k)
        out.append({i:(x*pow(j,-1,7))%7 for i,x in P.items()})
    for b in range(1,7):
        if pow(b,k,7) == 1:
            for r, row in enumerate(out):
                assert sum(x*pow(b,i,7) for i,x in row.items())%7 == comb(pow(b,w,7),r)%7
    return out

def base_support(k, a, extra, pure):
    # Upper bounds for supports of the pi^r coefficients of F^a.
    # Terms of order r>0 in F have degree at most min(k+r,7).
    # The degree of F on the residue field is k (or 7 with the extra root).
    if extra:
        first = {0,1,7}
    elif pure:
        first = {k}
    else:
        first = {0,k}
    f = [first]+[set(range(1+min(7,k+r))) for r in range(1,4)]
    W = [{0},set(),set(),set()]
    for _ in range(a):
        W = [{i+j for s in range(r+1) for i in W[s] for j in f[r-s]}
             for r in range(4)]
    return W

def audit(k, w, a, extra=False):
    P = interp(k,w)
    M = 20*k//6
    D = (7 if extra else k)*a
    # Compare the cyclic product at a degree not available to G.
    # For nonzero constant in the w=k-1 wraparound cases, order one
    # at T^(7w) already gives the contradiction.
    forced = (k,w,a) in [(3,2,3),(6,5,2),(6,5,3)] and not extra
    if forced:
        assert 7*w > M+1 and 7*w > D+1
        assert P[1] == {7*w:1}
    W = base_support(k,a,extra,forced)
    if extra and w == 5:
        # F mod pi is delta+c*(T^7-T), so [T^a]F^a=(-c)^a for a <= 2.
        D = a
    for m in range(1,4):
        L = (D+7*m*w)%(7*k)
        # For k=2,a=0 use (G-1)/pi, which is integral on every bottom disk.
        cutoff = min(20,M+m-int(k==2 and a==0))
        if L <= cutoff:
            continue
        sources = [(m-r,(L-j)%(7*k)) for r in range(m+1)
                   for j in P[r] if (L-j)%(7*k) in W[m-r]]
        if sources == [(0,D)]:
            return m,L
    raise AssertionError((k,w,a,extra))

def main():
    label_check()
    print("Checked all label assignments and cubic Fourier coefficients.")
    for k in (2,3,6):
        for w in sorted({1,k-1}):
            print("k =",k,"w =",w,"(order, index) for a = 0,1,2,3:",
                  [audit(k,w,a) for a in range(4)])
    for w in (1,5):
        print("Extra root, w =",w,"for a = 0,1,2:",
              [audit(6,w,a,True) for a in range(3)])
    print("All 26 coefficient cases passed.")

if __name__ == "__main__":
    main()
