"""Exhaust the R4 small-direction branch for each 1 <= A-L <= limit.

Uses only integer arithmetic. See SeventhGap.md for the derivation of
the quadratic equation, the search bounds, and the modular filters.
"""
from math import gcd, isqrt
from sys import argv

MODULI = (64, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
SQUARES = {p: {i*i % p for i in range(p)} for p in MODULI}


def discriminant_coeffs(d, w):
    # Delta/(2j-3d)^2, as a quartic in j in descending order
    return (d*d, 4*d*w-6*d**3, -5*d**4+6*d*d*w-4*w*w,
            -14*d**5+6*d**3*w, 21*d**6+2*d**4*w-11*d*d*w*w+4*w**3)


def possible_j(d, w, high):
    # A bit survives if its quartic value is a square modulo every p.
    low = d*d
    a,b,c,e,f = discriminant_coeffs(d, w)
    size = high-low+1
    if size <= 0:
        return
    bits = (1 << size)-1
    for p in MODULI:
        if bits.bit_count() <= 16:
            break
        sq = SQUARES[p]
        pattern = 0
        for i in range(p):
            x = (low+i) % p
            if ((((a*x+b)*x+c)*x+e)*x+f) % p in sq:
                pattern |= 1 << i
        # Each block contains 8 periods, aligned on a byte boundary.
        block = sum(pattern << (k*p) for k in range(8)).to_bytes(p, 'little')
        bits &= int.from_bytes(block*((size+8*p-1)//(8*p)), 'little')
    # Decode in bounded chunks so that removing a set bit is cheap.
    raw = bits.to_bytes((size+7)//8, 'little')
    for off in range(0, len(raw), 512):
        part = int.from_bytes(raw[off:off+512], 'little')
        while part:
            one = part & -part
            yield low+8*off+one.bit_length()-1
            part -= one


def roots(d, j, w):
    m = 2*j-3*d
    r = w-3*d*d+d*j
    l = 2*d*d-w
    # G(n) = A*n^2 + B*n + C
    A = l*l + m*j*l - m*m*d*d
    C = r*r + m*j*(d*j-w)
    B = A + C - (7*d*d-4*w)*(j*j-d*j+d*d-w)
    if A == 0:
        if B == 0:
            if C == 0:
                raise ArithmeticError(('unresolved zero polynomial',d,j,w))
            return
        if (-C) % B == 0:
            yield (-C)//B
        return
    delta = B*B-4*A*C
    if delta < 0:
        return
    s = isqrt(delta)
    if s*s != delta:
        return
    for numerator in {-B-s, -B+s}:
        if numerator % (2*A) == 0:
            yield numerator//(2*A)


def candidates(d):
    if d == 1:
        for n in range(2,1024):
            for a in range(isqrt(n)+1,n):
                yield n,a
        return
    cap = (d+2)*d**2*(3*d+2+d**3)//(d+1)
    for w in range(1,cap//(d*d)+1):
        for j in possible_j(d,w,cap//w):
            m = 2*j-3*d
            for n in roots(d,j,w):
                a, rem = divmod((2*d*d-w)*n+w-3*d*d+d*j,m)
                if rem == 0:
                    yield n,a


def check(limit):
    count = 0
    examples = set()
    for d in range(1,limit+1):
        for n,a in candidates(d):
            b = a-d
            if not (0 < b < a < n < a*a and n*a < b**3 and gcd(a,b)==1):
                continue
            N = n**7+1
            D,rem = divmod(N,a*n*n+b)
            if rem:
                continue
            if n >= 1024*d**8:
                raise ArithmeticError(('height bound failed', n,a,b))
            k = n**5-D*a
            if n < k < n**3 and (pow(k,7,N)+1) % N == 0:
                raise ArithmeticError(('counterexample',n,k,a,b))
            count += 1
            if d <= limit:
                examples.add((n,a,b))
    print('Gap range checked: 1 through',limit)
    print('Divisor candidates before the final root test:',count)
    print('First divisor candidates (n, A, L):',sorted(examples)[:16])
    print('Interior roots: 0')


if __name__ == '__main__':
    check(int(argv[1]) if len(argv)>1 else 40)

