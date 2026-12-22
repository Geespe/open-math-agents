"""Direct verification by trial division at the small crossing of the wait sum.
Run with Python 3.10+. No segment sieve or third-party packages are needed.
"""
from math import isqrt


def label(n):
    """Use the two-square factorization criterion and Legendre's theorem."""
    assert n > 0
    if isqrt(n)**2 == n:
        return 1
    while n % 4 == 0:
        n //= 4
    if n % 8 == 7:
        return 4
    x = n
    while x % 2 == 0:
        x //= 2
    p = 3
    while p*p <= x:
        exp = 0
        while x % p == 0:
            x //= p
            exp += 1
        if p % 4 == 3 and exp % 2:
            return 3
        p += 2
    return 3 if x % 4 == 3 else 2


def trace(m, last):
    y = m*m
    w = hits = 0
    for n in range(2, last+1):
        z = label(n)
        prev = y
        y += 1
        while label(y) != z:
            y += 1
        if z == 2:
            w += y-prev-1
            hits += 1
        yield n, z, y, w, hits


if __name__ == "__main__":
    small = {n: (z,y,w,t) for n,z,y,w,t in trace(2, 8)}
    assert small[8] == (2,17,1,3)
    print("seed n label output skips2 hits2 visits2")
    print(2, 8, *small[8], sum(small[8][-2:]))
    times = list(trace(4511,245))
    for n,z,y,w,t in times:
        if 179 <= n <= 185 or n == 212 or n>=242:
            print(4511,n,z,y,w,t,w+t)
    assert times[181-2][2:4] == (20457572,183)
    assert times[183-2][2:4] == (20457575,183)
    assert times[212-2][3] == 219

    assert times[245-2][1:4] == (2,20475684,245)
