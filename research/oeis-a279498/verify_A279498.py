"""Finite proof of the Rule 161 formula in https://oeis.org/A279498.

For the octant proof approach see chalu72's work in
https://github.com/lefttosolve2/open-math-agents/issues/148331.
This version reduces the local update to a finite rectangle by translations.

Reflect and swap the coordinates to get X >= m >= 0. Put d = n-X-m
and r = n mod 4. The proposed state F(r,d,m) is given by cell below.
At n=0 the origin is ON and every other site has d<0 and is OFF.
The five-cell update respects the reflections and swap. In the octant,
increasing X gives (d-1,m) and decreasing m gives (d+1,m-1).
Off the diagonal, decreasing X gives (d+1,m) and increasing m gives
(d-1,m+1). At m=0 both vertical moves increase m. On the diagonal,
two moves increase X and two decrease m, except at the origin where
all four increase X. Here n=d+2m must be nonnegative and congruent
to r modulo 4. Off the diagonal any r is possible by choosing X large.

The loop checks the update at all legal (r,d,m) in the rectangle
-2 <= d <= 42, 0 <= m <= 13. For d < -2 the exterior is uniform.
Rule 161 flips a uniform background, as required by the parity of n.
For d >= -2 outside the rectangle reduce (m,d) in this order.

1. For m >= 8 and d >= 23 subtract (4,12). This preserves e=d-3m.
   All six arguments (five current sites and one next site) still have
   m >= 3 and d >= 10, beyond every small-coordinate exception.
2. For m >= 14 and d <= 22 subtract (4,0). Even after reduction,
   e <= -8 at the center and e <= -4 at all six arguments. Thus inside
   the diamond only the front branch applies, and d is unchanged.
3. For d >= 43 and m < 8 subtract (0,12). Even after reduction,
   e >= 10 at the center and e >= 6 at all six arguments. All d >= 30,
   so only the interior and the periodic parts of the axis rows apply.

Each move preserves the residues m mod 4 and d mod 12, the stencil
type, and legality on the diagonal. Hence it leaves every bit used in
the update unchanged. Since m+d decreases, the loop proves the update
everywhere. Induction on n now gives the entire grid.

Reading m=0 in decimal gives a(n) below. Summing the three terms
over even stages gives the ordinary generating function
  1/((1-z^2)(1-100*z^2)) + 10*z^4/(1-100*z^2) + 1000*z^8/(1-10000*z^4).
Over the denominator (1-z^2)(1-10000*z^4) its numerator is
  1 + 100*z^2 + 10*z^4 + 990*z^6 - 1000*z^10.
Thus the published recurrence for n>6 has exactly one exception, n=10.
"""

import argparse
from pathlib import Path


def cell(r, d, m):
    if d < 0:
        return r % 2 == 1
    if m == 0:
        return r % 2 == 0 and (d % 2 == 0 or d == 3 or (r == 0 and d == 5))
    if m == 1:
        if r % 2:
            return d % 2 == 1 and d >= r + 2
        return d in (0, 2) or (r == 0 and d in (3, 4))
    if m == 2 and r == 3 and d == 8:
        return True
    if d - 3 * m < (1, 2, 0, 0)[(m + r) % 4]:
        t = d + 3 * r
        return t == 0 or (t % 12 in (2, 3, 4, 6, 8) and not (r == 1 and t <= 4))
    return (3 * r - d - 2 * m) % 4 == 0


def check_updates():
    count = 0
    for m in range(14):
        for d in range(-2, 43):
            for r in range(4):
                outer = cell(r, d - 1, m)
                side = cell(r, d - 1, m + 1)
                inner = cell(r, d + 1, m - 1) if m else side
                sums = [outer + cell(r, d + 1, m) + side + inner]
                if d + 2 * m >= 0 and (d + 2 * m) % 4 == r:
                    sums.append(2 * (outer + inner) if m else 4 * outer)
                for diagonal, neighbors in enumerate(sums):
                    index = cell(r, d, m) + 2 * neighbors
                    updated = (161 >> index) & 1
                    if updated != cell((r + 1) % 4, d + 1, m):
                        raise AssertionError((r, d, m, diagonal))
                    count += 1
    return count


def a(n):
    """Read the axis digits in base 10 with the origin in the units place."""
    if n < 0:
        raise ValueError("Stage must be nonnegative")
    if n % 2:
        return 0
    alternating = (100 ** (1 + n // 2) - 1) // 99
    extra3 = 10 ** (n - 3) if n >= 4 else 0
    extra5 = 10 ** (n - 5) if n >= 8 and n % 4 == 0 else 0
    return alternating + extra3 + extra5


def compare_file(path):
    count = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            n, value = map(int, line.split())
            if a(n) != value:
                raise AssertionError(f"b-file mismatch at stage {n}")
            count += 1
    if not count:
        raise ValueError("Empty b-file")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check the Rule 161 octant proof.")
    parser.add_argument("bfile", nargs="?", type=Path, help="local OEIS b279498.txt")
    args = parser.parse_args()
    print(f"Verified {check_updates()} local updates.")
    print(f"a(10) = {a(10)}, recurrence prediction = {a(8) + 10000 * (a(6) - a(4))}.")
    if args.bfile:
        print(f"Verified {compare_file(args.bfile)} b-file entries.")
