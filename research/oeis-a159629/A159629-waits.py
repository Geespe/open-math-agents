"""Inspect the search-rate criterion of A159629-unused.tex, Section 8.

Run with any positive roots or with none for the default sample.
Counts and rates are exact until the display conversion to decimals.
"""

from fractions import Fraction
from math import isqrt, log
from sys import argv


def labels(lo, n):
    """Minimum square count on the consecutive integers [lo, lo + n)."""
    hi = lo + n
    ans = bytearray([3]) * n
    four = 1
    while 7 * four < hi:
        for i in range((7 * four - lo) % (8 * four), n, 8 * four):
            ans[i] = 4
        four *= 4
    for x in range(1, isqrt((hi - 1) // 2) + 1):
        xx = x * x
        y = x if lo <= 2 * xx else 1 + isqrt(lo - xx - 1)
        while xx + y * y < hi:
            ans[xx + y * y - lo] = 2
            y += 1
    for x in range(isqrt(lo - 1) + 1, isqrt(hi - 1) + 1):
        ans[x * x - lo] = 1
    return ans


def evaluate(k):
    if k < 1:
        raise ValueError("expected a positive root")
    inp = labels(k * k + 1, 2 * k)
    origin = (2 * k + 1)**2 + 1
    out = labels(origin, 8 * k + 32)
    end = 4 * k + 2
    a, b = inp.count(2), out.count(2, 0, end)
    assert a and b and inp.count(1) == 0 and out[end] == 1
    i = 0
    skips = [0] * 5
    for c in inp:
        j = out.find(c, i)
        while j < 0:
            old = len(out)
            out.extend(labels(origin + old, old))
            j = out.find(c, old)
        skips[c] += j - i
        i = j + 1
    assert i == 2 * k + sum(skips)
    ratio = Fraction(a, a + skips[2]) / min(
        Fraction(a, 2 * k), Fraction(19 * b, 10 * end))
    return a, b, skips[2], skips[3] + skips[4], i <= end, ratio


if __name__ == "__main__":
    print("k M(I) M(J) B2 B34 fit ratio (ratio-1)*loglog(k)")
    for k in list(map(int, argv[1:])) or [10**d for d in range(2, 7)]:
        a, b, b2, b34, fit, ratio = evaluate(k)
        gap = f"{float(ratio - 1) * log(log(k)):.6f}" if k > 1 else "-"
        print(k, a, b, b2, b34, fit, f"{float(ratio):.6f}", gap)
