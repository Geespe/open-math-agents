"""Certify simultaneous sparse prefixes for actual c, by congruences.
Python 3.10+. All arithmetic used in verification is exact.
The output roots in this example are prescribed starts, not identities
asserted for any walk from n=1.
"""
from math import isqrt, gcd
from itertools import count


def square(u):
    return isqrt(u)**2 == u


def primes():
    # Independent trial division, only primes congruent to 3 modulo 4.
    for p in count(3, 4):
        if all(p % u for u in range(3, isqrt(p) + 1, 2)):
            yield p


def progression(forms, a, H):
    # k=a mod P fixes every Legendre bit at offsets 1..H.
    bound = max((u*a+v)**2 for u, v in forms) + H
    P = 1 << (8*bound).bit_length()
    ps = primes()
    congr = [(a % P, P)]
    for u, v in forms:
        # Each nonsquare offset receives a distinct p with v_p = 1.
        for i in range(1, H+1):
            if square(i):
                continue
            for p in ps:
                if p <= H:
                    continue
                b = pow(-i, (p+1)//4, p)
                if (b*b+i) % p == 0:
                    break
            if (b*b+i) % (p*p) == 0:
                b += p
            z = (b-v)*pow(u, -1, p*p) % (p*p)
            residue = (u*z+v)**2 + i
            assert residue % p == 0 and residue % (p*p) != 0
            congr.append((z, p*p))
    # Check the CRT hypotheses exactly. The least solution is unnecessary.
    assert len(congr) == 1+len(forms)*(H-isqrt(H))
    assert gcd(P, 2) == 2 and all(n%2 for _, n in congr[1:])
    assert all(congr[i-1][1] < congr[i][1] for i in range(2, len(congr)))
    assert all(0 <= x < y for x, y in congr)
    return P, len(congr)-1, isqrt(congr[-1][1])


def label(z, i):
    if square(i):
        return 2
    n = z*z+i
    while n%4 == 0:
        n //= 4
    return 4 if n%8 == 7 else 3


def walk(a, b, J, H):
    pos = w = v = mx = 0
    for i in range(1, J*J+1):
        requested = label(a, i)
        start = pos
        pos += 1
        while pos <= H and label(b, pos) != requested:
            pos += 1
        assert pos <= H
        skip = pos-start-1
        if requested == 2:
            assert square(pos)
            w += skip
            mx = max(mx, skip)
        else:
            v += skip
        assert i+w+v == pos
    return pos, w, v, mx


if __name__ == "__main__":
    J, H = 48, 6400
    forms = [(1, 0), (2, -4), (2, 0), (2, 1), (2, 2)]
    for a in (0, 4):
        P, total, largest = progression(forms, a, H)
        print(f"k = {a} (mod {P}), plus {total} distinct odd prime-square conditions.")
        print(f"largest prime {largest}, k > {H}, J = {J}, input length = {J**2}")
        print("start root, final offset, W, V, largest two-wait")
        for u, v in forms[1:]:
            ans = walk(a, u*a+v, J, H)
            print(f"{u}k{v:+d}", *ans)
            if (u*a+v)**2 == a*a:
                assert ans == (J**2, 0, 0, 0)
            else:
                assert ans[1] > 0

