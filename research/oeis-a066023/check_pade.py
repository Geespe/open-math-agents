"""Exact finite cross-checks for Quotient.md, Python 3, standard library only."""

from fractions import Fraction as F
from math import comb


def choose(a, k):
    out = F(1)
    for j in range(k):
        out = out * (a - j) / (j + 1)
    return out


def multiply(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def diff(a, b):
    assert len(a) == len(b)
    return [x - y for x, y in zip(a, b)]


def diagonal(r, c):
    return [comb(2*r-i, r) * choose(r+c, i) for i in range(r+1)]


def shifted(r, c):
    weights = [choose(r+c, i)*choose(r-c, r-i) for i in range(r+1)]
    assert min(weights) > 0
    return [sum(weights[i]*comb(i, j) for i in range(j, r+1)) for j in range(r+1)]


def audit(limit=32):
    assert __debug__
    c = F(1, 7)
    assert 7**7 <= 10**6
    assert 42*3**6 == 30618
    assert 1764**2 < 30618*2**7
    assert 84**2 < 30618
    assert 7*31**6 > 2*32**6
    assert F(10, 4)*F(32, 31) < 3
    assert 40*F(33, 32) <= 42
    assert 7**35 > 30618
    s = F(1, 32)
    assert s*s/(4*(1-s)**3) < 1
    scale = 1
    for r in range(limit+1):
        if r:
            scale *= 7
            k = r
            while k % 7 == 0:
                scale *= 7
                k //= 7
        p = diagonal(r, c)
        q = diagonal(r, -c)
        assert p == shifted(r, c) and q == shifted(r, -c)
        assert all(a >= b > 0 for a, b in zip(p, q))
        assert scale <= 10**r
        assert all((scale*x).denominator == 1 for x in p+q)
        size = 2*r+1
        power = [choose(c, k) for k in range(size+10)]
        err = multiply(power, q)[:len(power)]
        err = diff(err, p + [F(0)]*(len(err)-len(p)))
        lead = abs(choose(r+c, size))
        assert 0 < lead <= c/4**r
        assert err[:size] == [0]*size and err[size] == lead
        for j in range(9):
            assert err[size+j+1]/err[size+j] == -(r+1-c+j)*(r+1+j)/((2*r+2+j)*(j+1))
        det = diff(multiply(diagonal(r+1,c), q), multiply(p, diagonal(r+1,-c)))
        assert det == [0]*size + [lead*comb(2*r+2, r+1)]
    print("Passed exact coefficient, denominator, Taylor and determinant checks for r = 0 through", limit)


if __name__ == "__main__":
    audit()
