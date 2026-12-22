"""Check the two numerical exclusions in Mapika's proof for OEIS A010915.

Mapika's written proof explains the reduction to the Pisot and Salem
cases and Boyd's backward extension test.
https://github.com/Mapika/open-math-agents/blob/54518cab540595b01fad241e9400911d672d475c/research/pisot-e-6-16/nonrecurrence.md

This independent implementation uses the Taylor coefficients of all Schur
iterates. It does not depend on Mapika's verifier, on Lean, or on any
third-party package. Run with "python verify_schur.py".
"""

from collections import Counter


# An interval (lo, hi) represents [lo/SCALE, hi/SCALE]. Use arbitrary
# precision integers, rounding every lower bound down and upper bound up.
SCALE = 10**100


def point(x):
    return (x * SCALE, x * SCALE)


ZERO = point(0)
ONE = point(1)
HALF = (SCALE // 2, SCALE // 2)


def ceil_div(n, d):
    return -((-n) // d)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def mul(x, y):
    products = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return min(products) // SCALE, ceil_div(max(products), SCALE)


def reciprocal(x):
    assert 0 < x[0] <= x[1]
    return SCALE**2 // x[1], ceil_div(SCALE**2, x[0])


def limit_bounds():
    """Enclose L, the limit of r_n = a_(n+1)/a_n.

    Rounding gives |r_(i+1) - r_i| <= 1/(2 a_(i+1)). All r_i exceed
    5/2 by induction, since the possible loss from r_0 = 8/3 is bounded
    by (1/12) sum_(j >= 0) (2/5)^j = 5/36 < 1/6. Summing from n gives
    |r_n - L| <= 5/(6 a_n) < 1/a_n.
    """
    p, q = 6, 16
    for _ in range(300):
        p, q = q, (2 * q * q + p) // (2 * p)
    bounds = ((q - 1) * SCALE // p, ceil_div((q + 1) * SCALE, p))
    assert 2699 * SCALE // 1000 < bounds[0] <= bounds[1] < 27 * SCALE // 10
    return bounds


def check_salem(L):
    """If the Salem case held, the integer predecessor z would satisfy
    |L^2 z + 16 - 55L + 32L^2 - 6L^3| <= (1+L)/2.
    Solve for z using interval arithmetic.
    """
    inv = reciprocal(L)
    inv_squared = mul(inv, inv)
    center = sub(
        add(mul(point(6), L), mul(point(55), inv)),
        add(point(32), mul(point(16), inv_squared)),
    )
    radius = mul(mul(HALF, add(ONE, L)), inv_squared)
    lower, upper = center[0] - radius[1], center[1] + radius[1]
    assert 21216 * SCALE // 10000 < lower <= upper < 26294 * SCALE // 10000
    assert ceil_div(lower, SCALE) > upper // SCALE
    print("Salem predecessor would satisfy 2.1216 < z < 2.6294.")


def next_coefficients(rows):
    """Return pairs (A_k, B_k) for k = 0, ..., n.

    After n integer coefficients have been chosen, rows[k] contains
    coefficients of degrees 0, ..., n-k-1 of the k-th Schur iterate F_k.
    The next coefficient of F_k, of degree n-k, is A_k + B_k g_n,
    where the free real parameter g_n = F_n(0) belongs to [-1, 1].

    The inverse Schur identity with g = F_k(0) and H = F_(k+1) is

        F_k (1 + g x H) = g + x H.

    Thus the coefficient of degree j >= 1 of F_k is

        (1 - g^2) H[j-1] - g sum_(i=1)^(j-1) F_k[i] H[j-1-i].

    Only H[j-1] is new. This gives the affine dependence by induction
    starting with the constant term of F_n.
    """
    a, b = ZERO, ONE
    pairs = [(a, b)]
    for k in reversed(range(len(rows))):
        g = rows[k][0]
        h = rows[k + 1] if k + 1 < len(rows) else []
        assert len(rows[k]) == 1 + len(h)
        convolution = ZERO
        for c, e in zip(rows[k][1:], reversed(h)):
            convolution = add(convolution, mul(c, e))
        factor = sub(ONE, mul(g, g))
        a = sub(mul(factor, a), mul(g, convolution))
        b = mul(factor, b)
        pairs.append((a, b))
    pairs.reverse()
    return pairs


def check_pisot(L):
    """Exclude every integral Taylor series U = +/- P/P* from a Pisot L.

    P is the monic minimal polynomial and P* its reciprocal. Choose the
    sign so u_0 > 0. F_0 = (1-Lx) U/(L-x) is bounded by 1 on the disk.
    Its coefficients c_n obey L c_n = u_n - L u_(n-1) + c_(n-1),
    taking both negative-index coefficients to be zero.
    """
    inv = reciprocal(L)
    trace = add(L, inv)
    assert 3 * SCALE < trace[0] <= trace[1] < 4 * SCALE
    levels = Counter()

    def visit(previous_u, rows):
        n = len(rows)
        levels[n] += 1
        # Reaching length 51 would invalidate the certificate.
        assert n < 51
        pairs = next_coefficients(rows)
        a, b = pairs[0]
        assert b[0] > 0
        previous_c = rows[0][-1] if n else ZERO
        # For |g_n| <= 1, c_n = A_0 + B_0 g_n lies in this interval.
        possible_c = add(a, (-b[1], b[1]))
        possible_u = sub(mul(L, add(point(previous_u), possible_c)), previous_c)
        lo = ceil_div(possible_u[0], SCALE)
        hi = possible_u[1] // SCALE
        for u in range(lo, hi + 1):
            if n == 0 and u <= 0:
                continue
            if n == 1 and previous_u == 1 and u == 0:
                # Here g_0 = 1/L and g_1 = -1 exactly. By the maximum
                # modulus principle F_1 is constant, so U = 1. Then
                # the roots of P come in reciprocal pairs. Since L is
                # the sole root outside the disk and none are on its
                # boundary, P has roots L and 1/L only. Their sum would
                # be integral, contrary to the trace bounds above.
                continue
            c = sub(mul(add(point(u), previous_c), inv), point(previous_u))
            g = mul(sub(c, a), reciprocal(b))
            if g[0] > SCALE or g[1] < -SCALE:
                continue
            # Never silently prune an undecided or boundary case.
            assert -SCALE < g[0] <= g[1] < SCALE
            new = [add(t, mul(r, g)) for t, r in pairs]
            new[0] = c  # The direct bound here avoids excess interval width.
            visit(u, [old + [x] for old, x in zip(rows + [[]], new)])

    visit(0, [])
    assert sum(levels.values()) == 34820
    assert levels[50] == 1 and levels[51] == 0
    print("Schur prefixes by length from 0 through 51")
    print([levels[i] for i in range(52)])
    print("34,820 prefixes visited, including the empty prefix. None reach length 51.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or -OO to enable all certificate checks.")
    L = limit_bounds()
    print(f"Limit lies in [{L[0]}, {L[1]}] / 10^100.")
    check_salem(L)
    check_pisot(L)


if __name__ == "__main__":
    main()
