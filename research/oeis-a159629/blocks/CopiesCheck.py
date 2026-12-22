"""Small independent checks of the A159629 scaled-copy and suffix theorems.
Python 3.10+, standard library only. No files or network needed.
"""
from math import isqrt, lcm


def minimum_labels(last):
    c = bytearray(last + 1)
    squares = [x * x for x in range(1, isqrt(last) + 1)]
    for n in range(1, last + 1):
        best = 5
        for s in squares:
            if s > n:
                break
            best = min(best, 1 + c[n - s])
        c[n] = best
    return c


def direct_label(n):
    if n == 0:
        return 0
    if isqrt(n)**2 == n:
        return 1
    while n % 4 == 0:
        n //= 4
    if n % 8 == 7:
        return 4
    for x in range(1, isqrt(n // 2) + 1):
        y = n - x * x
        if isqrt(y)**2 == y:
            return 2
    return 3


def initial_suffix(N, label):
    t = N * N
    for i in range(1, 2*N - 1):
        if label(t - i) != label(4*t - i):
            return i - 1
    return 2*N - 2


def scaled_chains(f, a, t, c):
    # All nodes considered are strictly before the first contact.
    depth = [0] * t
    offsets = set()
    for x in range(t - 1, a - 1, -1):
        y = f[x]
        assert 4*x < y < 4*t and c[x] == c[y]
        offsets.add(y-x)
        if y % 4 == 0:
            j = y // 4
            assert x < j < t and c[x] == c[j]
            depth[x] = 1 + depth[j]
    rows = []
    for r in range(1, max(depth) + 2):
        Q = 4**r
        multiples = {x for x in range(a, t) if x % Q == 0}
        starts = {x for x in range(a, t) if depth[x] >= r}
        assert len(multiples - starts) <= 2*r*len(offsets)
        assert len(starts - multiples) <= 2*r*len(offsets)
        assert all(x + r < t for x in starts)
        rows.append((r, len(starts), len(multiples), len(multiples-starts),
                     len(starts-multiples)))
    return len(offsets), rows


def main():
    c = minimum_labels(60000)
    assert all(c[n] == direct_label(n) for n in range(len(c)))
    print("Minimum-square recurrence and direct test agree through 60000.")
    for N in range(2, 123):
        t = N*N
        v = (N & -N).bit_length() - 1
        s = initial_suffix(N, c.__getitem__)
        if v == 0:
            assert s <= 1 and c[t-2] != c[4*t-2]
        else:
            Q = 4**(v-1)
            assert c[t-Q] == 3 and c[4*t-Q] == 4 and s < Q
    print("Forced mismatches checked for 2 <= N <= 122.")
    print("q  N  equal_suffix_length  next_input_label  next_target_label")
    for q in range(3):
        Q = 4**q
        u = lcm(*range(1, Q, 2))
        N = 2**(q+1)*u
        t = N*N
        s = initial_suffix(N, direct_label)
        assert s == Q-1
        print(q, N, s, direct_label(t-Q), direct_label(4*t-Q))

    print("Checking first contacts for m = 3,...,42.")
    threshold_tests = 0
    for m in range(3, 43):
        f = [0, m*m]
        y = f[1]
        for i in range(2, 10001):
            y += 1
            while c[y] != c[i]:
                y += 1
            f.append(y)
        t = next(i for i in range(1, len(f)) if f[i] <= 4*i)
        if m >= 25:
            assert t == 7392
        for a in {1, isqrt(t-1)**2}:
            R, rows = scaled_chains(f, a, t, c)
            if m == 25:
                print(f"m={m}, first contact={t}, a={a}, runs={R}")
                print("depth starts multiples missing extra")
                for row in rows:
                    print(*row)
        for N in range(2, 101):
            t = N*N
            Q = initial_suffix(N, c.__getitem__) + 1
            assert c[t-Q] != c[4*t-Q]
            assert (f[t] <= 4*t) == (f[t-Q] < 4*t-Q)
            threshold_tests += 1
    print("Strict threshold equivalences verified:", threshold_tests)


if __name__ == "__main__":
    main()
