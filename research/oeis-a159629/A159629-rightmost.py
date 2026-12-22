"""Finite rightmost embeddings for OEIS A159629. Requires Python 3.8+."""

import sys
from math import isqrt


def labels(n):
    v = bytearray([3]) * (n + 1)
    p = 1
    while 7 * p <= n:
        for t in range(7 * p, n + 1, 8 * p):
            v[t] = 4
        p *= 4
    for a in range(1, isqrt(n // 2) + 1):
        for b in range(a, isqrt(n - a * a) + 1):
            v[a * a + b * b] = 2
    for a in range(1, isqrt(n) + 1):
        v[a * a] = 1
    v[0] = 0
    return v


def forward(c, m, n, bound):
    t = m*m
    for i in range(2, n + 1):
        t += 1
        while t <= bound and c[t] != c[i]:
            t += 1
        if t > bound:
            return None
    return t


def backward(c, n, bound):
    t = bound + 1
    first = None
    for i in range(n, 0, -1):
        t -= 1
        while t >= 1 and c[t] != c[i]:
            t -= 1
        assert t >= i
        if i == 2:
            first = t
    assert t == isqrt(first-1)**2
    return first, isqrt(t)


def main(roots):
    if min(roots) < 2:
        raise ValueError("The roots must be at least two.")
    c = labels(4 * max(roots)**2)
    # Check the labels independently via the additive recurrence.
    for i in range(1, min(len(c), 10001)):
        assert c[i] == 1 + min(c[i-j*j] for j in range(1, isqrt(i)+1))
    print("root, n, end bound, last viable color-2 point, largest seed root")
    for k in roots:
        n = k*k
        base = forward(c, 2, n, 4*n)
        assert base is not None
        for bound in (base, 4*n):
            first, m = backward(c, n, bound)
            assert forward(c, m, n, bound) is not None
            assert forward(c, m+1, n, bound) is None
            print(k, n, bound, first, m, sep=", ")


if __name__ == "__main__":
    main(list(map(int, sys.argv[1:])) or [7, 28, 97, 200, 500, 1000, 2000])
