"""Exact checks for A177356Compression.md. Run with Python 3.10 or later."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd


@lru_cache(None)
def codes(b, D, h):
    if not h:
        return [(0, 0)]
    return [(d + b * u, b * (u + w))
            for u, w in codes(b, D, h - 1) for d in range(D)]


def table(b, D, h, r):
    B = D ** h
    bins = [0] * B
    for u, w in codes(b, D, h):
        bins[(w - r * u) % B] += 1
    return bins


def orbit(b, n, x, h):
    first = 0 if x == 0 else None
    U = 0
    for i in range(1, h + 1):
        d, x = divmod(b * x, n + i)
        U = b * U + d
        if x == 0 and first is None:
            first = i
    return x, U, first


def prime_powers(n):
    for p in range(2, n + 1):
        if n % p == 0:
            q = 1
            while n % p == 0:
                n //= p
                q *= p
            yield p, q


def alphabets(b):
    choices = [(1, q) for p, q in prime_powers(b)]
    for tup in product(*choices):
        D = 1
        for q in tup:
            D *= q
        yield D


def exact_moments(b, D, h, totals):
    B = D ** h
    assert sorted(u % B for u, _ in codes(b, D, h)) == list(range(B))
    orders = [1, 2, 3, 4, 6]
    F = {s: [] for s in orders}
    M = []
    for r in range(B):
        counts = table(b, D, h, r)
        pieces = Counter(((w - r * u) % B, u % D) for u, w in codes(b, D, h))
        M.append(max(counts))
        for s in orders:
            F[s].append(sum(c ** s for c in counts))
            if h:
                sub = table(b, D, h - 1, r - 1)
                assert sum(c ** s for c in pieces.values()) == D * sum(c ** s for c in sub)
                totals['same first digit identities'] += 1
        assert sum(counts) == B
        totals['histograms'] += 1
    return F, M


def check_blocks(b, D, h, data, totals):
    B = D ** h
    F, M = data[D, h]
    for k in range(1, h):
        l = h - k
        A, L = D ** k, D ** l
        F1, M1 = data[D, k]
        F2, M2 = data[D, l]
        for r in range(B):
            assert M[r] <= M1[r % A] * M2[(r - k) % L]
            for s in F:
                assert F[s][r] <= F1[s][r % A] * F2[s][(r - k) % L]
                totals['moment products'] += 1
    if h < 2 or D == 1:
        return
    l = h // 2
    k = h - l
    A, L = D ** k, D ** l
    F1, _ = data[D, k]
    F2, _ = data[D, l]
    prev, _ = data[D, h - 1]
    Emax = max(max(data[D // q, l][1]) for p, q in prime_powers(D))
    for s in [2, 3, 4]:
        assert (sum(F[s]) - D ** 2 * sum(prev[s])) <= (
            s * (s - 1) * b * Emax * sum(F1[s]) * max(F2[s - 1]) * L)
        totals['averaged recurrences'] += 1

    # Exhaust all low rows, words and conditional cosets without sampling.
    for r0 in range(A):
        low = {}
        for u, w in codes(b, D, k):
            low.setdefault((w - r0 * u) % A, []).append(u)
        high = table(b, D, l, r0 - k)
        for group in low.values():
            for u, v in product(group, repeat=2):
                if u % D == v % D:
                    continue
                g = gcd(u - v, L)
                p, q = next((p, q) for p, q in prime_powers(D) if (u - v) % q)
                E = D // q
                assert ((q // p) * E ** l) % g == 0
                bound = (q // p) * max(data[E, l][1])
                for j in range(g):
                    assert g * sum(high[j::g]) <= L * bound
                    totals['conditional cosets'] += 1
                    if g > 1 and E > 1:
                        totals['mixed prime cosets'] += 1
        # Recover the full histogram by the shift formula for each lift.
        inv = pow((b // D) ** k, -1, L)
        for R in range(L):
            r = r0 + A * R
            actual = table(b, D, h, r)
            predicted = [0] * B
            for u, w in codes(b, D, k):
                z = w - r0 * u
                y0 = z % A
                for Y in range(L):
                    a = inv * (Y + R * u - z // A) % L
                    predicted[y0 + A * Y] += high[a]
            assert actual == predicted
            totals['split entries'] += B


def check_trajectories(totals):
    for b in range(2, 13):
        for n in range(1, 151):
            for h in range(1, 9):
                B = b ** h
                if B > 3000:
                    break
                hist = table(b, b, h, n + h)
                ys = Counter()
                pairs = set()
                for x in range(n):
                    y, U, first = orbit(b, n, x, h)
                    assert 0 <= y < n + h and (U, y) not in pairs
                    pairs.add((U, y))
                    v = U
                    W = 0
                    for j in range(h):
                        v, a = divmod(v, b)
                        W += j * b ** j * a
                    assert v == 0 and x * B + W == (n + h) * U + y
                    assert (first is not None) == (y == 0)
                    ys[y] += 1
                    totals['actual launches and deadlines'] += 1
                assert all(c <= hist[y % B] for y, c in ys.items())
                if n + h >= 2 * B:
                    assert ys[0] == hist[0]
        for h in range(1, 9):
            B = b ** h
            if B > 800:
                break
            found = 0
            for m in range(2 * B, 3 * B):
                n = m - h
                expected = sum((w - m * u) % B == 0 and gcd(u, b) == 1
                               for u, w in codes(b, b, h))
                got = 0
                for x in range(n):
                    y, U, first = orbit(b, n, x, h)
                    if y == 0 and gcd(U, b) == 1:
                        assert first == h
                        got += 1
                assert got == expected
                found += got
                totals['first hit rows'] += 1
            assert found == (B // b) * sum(gcd(a, b) == 1 for a in range(b))
            totals['complete row periods'] += 1


def check_affine(totals):
    # Independently enumerate launches for the rational targets of Section 6.
    for b in range(2, 9):
        for h in range(1, 7):
            B = b ** h
            if B > 76:
                break
            for a, c, q in [(0, 1, 1), (1, 0, 2), (1, 1, 2),
                            (2, -1, 3), (1, 2, 3), (3, -2, 4)]:
                start = (2 * B * q + c + q - a - 1) // (q - a)
                count = 0
                for m in range(start, start + q * B):
                    y, rem = divmod(a * m + c, q)
                    if rem:
                        continue
                    assert 0 <= y <= m - 2 * B
                    n = m - h
                    observed = set()
                    for x in range(n):
                        endpoint, U, _ = orbit(b, n, x, h)
                        if endpoint == y and gcd(q * U + a, b) == 1:
                            assert (x, U) not in observed
                            observed.add((x, U))
                    expected = {((m * U - W + y) // B, U) for U, W in codes(b, b, h)
                                if gcd(q * U + a, b) == 1
                                and (m * (q * U + a) + c - q * W) % (q * B) == 0}
                    assert observed == expected
                    count += len(observed)
                    totals["affine target rows"] += 1
                predicted = B
                for p, _ in prime_powers(b):
                    if q % p:
                        predicted = predicted // p * (p - 1)
                assert count == predicted
                totals["affine target periods"] += 1


def main():
    totals = Counter()
    for b in [2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 30]:
        data = {}
        # A proper alphabet is also tested at depths above those used by b.
        for D in sorted(alphabets(b)):
            for h in range(12):
                if D ** h > 1100:
                    break
                data[D, h] = exact_moments(b, D, h, totals)
                check_blocks(b, D, h, data, totals)
    check_trajectories(totals)
    check_affine(totals)
    for key, count in sorted(totals.items()):
        print(f"{key:36s} {count:12,d}")


if __name__ == "__main__":
    main()

