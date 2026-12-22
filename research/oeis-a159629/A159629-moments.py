"""Reproduce Section 7 of A159629-runs.tex with Python 3.8 or later.

Run without arguments for the table or pass positive integer roots.
Only integer arithmetic is used for the matching test. The displayed
averages, including the trigonometric moment F, are rounded.
"""

import math
import sys


def norms(lo, hi):
    """Flag all sums of two squares in [lo, hi), including squares."""
    a = bytearray(hi - lo)
    for x in range(math.isqrt((hi - 1) // 2) + 1):
        xx = x * x
        y = x if 2 * xx >= lo else math.isqrt(lo - xx - 1) + 1
        while xx + y*y < hi:
            a[xx + y*y - lo] = 1
            y += 1
    return a


def capacity(d):
    p = 1
    while d % 4 == 0:
        d //= 4
        p *= 4
    return 8*p - 1


def compatible(x, y):
    a, b = x % 8, y % 8
    return (a != 7 or b in (0, 4, 7)) and (b != 7 or a in (0, 4, 7))


def experiment(k):
    if k < 1:
        raise ValueError("The root must be positive.")
    x0, y0 = k*k, (2*k+1)**2
    inp = norms(x0 + 1, x0 + 1 + 2*k)
    out = norms(y0, y0 + 7*k + 128)
    m = sum(inp)
    q, j = 4, 1
    while 16*m*q <= 2*k:
        q *= 4
        j += 1
    x, y = x0, y0
    total_a = total_e = 0
    f = 0.
    # Access past the precomputed interval raises IndexError. No
    # unexamined portion of the interval is assumed to be norm-free.
    for xn, is_norm in enumerate(inp, x0+1):
        if not is_norm:
            continue
        g, d = xn-x, y-x
        if g+1 >= 9*q//4:
            f += math.sin(math.pi*(d % q)/q)**2
        b, s = 0, capacity(d)
        while s < g+1:
            b += 1
            s += capacity(d+b)
        w = y+1
        for n in range(x+1, xn):
            while out[w-y0] or not compatible(n, w):
                w += 1
            w += 1
        z = max(w, y+g+b)
        yn = z
        while not out[yn-y0]:
            yn += 1
        total_a += z-y-g
        total_e += yn-z
        x, y = xn, yn
    assert total_a + total_e == (y-y0) - (x-x0)
    assert f*q <= total_a*28*j + 1e-6
    return m, q, 2*k/m, total_e/m, total_a/m, f/m, total_e+total_a


def main(roots):
    print("k  M  Q  lambda  mean_E  mean_A  F  total_excess  excludes_fit")
    for k in roots:
        m, q, lam, e, a, f, s = experiment(k)
        print(k, m, q, f"{lam:.3f} {e:.3f} {a:.3f} {f:.3f}", s, s > 2*k+2)


if __name__ == "__main__":
    main(list(map(int, sys.argv[1:])) or [10**i for i in range(3, 7)])
