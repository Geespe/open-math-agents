"""Exact checks for A177356Overlap.lean and the accompanying paper argument."""
from math import gcd


def track(b, q, a, h, k):
    word = []
    for _ in range(k):
        d, r = divmod(b * a, q)
        a, h = r, b * (h - a)
        word.append(d)
    return a, h, word


def check_tracks():
    seen = pairs = arcs = 0
    for b in range(2, 9):
        for q in range(2, 101):
            if gcd(b, q) != 1:
                continue
            k = 1
            while b**k <= 2*q:
                k += 1
            good = []
            cap = b*q//(b-1)
            for a in range(1, q):
                # For fixed slope at most one integer intercept fits k steps.
                end, v, word = track(b, q, a, 0, k)
                h = (-v + b**k - 1)//b**k
                w = v + b**k*h
                if w > cap:
                    continue
                assert 0 <= h <= cap and 0 < end < q
                assert track(b, q, a, h, k) == (end, w, word)
                assert (end - b**k*a) % q == 0
                assert (w - b**k*(h-k*a)) % q == 0
                if k >= 3:
                    if b == 2:
                        assert abs(4*(h-3*a+q*word[0])) <= q
                    else:
                        assert 0 <= 2*(h-a) <= q
                    arcs += 1
                good.append(((a,h,end,w), word))
            seen += len(good)
            sums = {}
            for U, A in good:
                for V, B in good:
                    key = tuple(x+y for x,y in zip(U,V))
                    total = tuple(x+y for x,y in zip(A,B))
                    assert sums.setdefault(key,total) == total
                    pairs += 1
    return seen, pairs, arcs


def test_overlaps():
    tested = 0
    for b in range(2,10):
        for n in range(3,45):
            for x in range(1,n):
                y = [x]
                d = []
                for j in range(1,120):
                    z, r = divmod(b*y[-1], n+j)
                    if r == 0:
                        break
                    y.append(r)
                    d.append(z)
                for p in range(1,min(24,len(d))):
                    u, h = y[p]-x, p*x-n*(y[p]-x)
                    for i in range(len(d)-p):
                        if d[i] != d[p+i]:
                            break
                        u, h = b*u-p*d[i], b*(h-u)
                        assert u == y[p+i+1]-y[i+1]
                        assert h == p*y[i+1]-(n+i+1)*u
                        tested += 1
    return tested


if __name__ == "__main__":
    print("Tracks, pairs and arc checks", check_tracks())
    print("Equal digit steps", test_overlaps())

