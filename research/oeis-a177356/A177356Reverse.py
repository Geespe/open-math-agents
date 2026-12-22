"""Exact checks for the inverse formula in A177356Reverse.lean (standard Python)."""


from math import gcd


def inverse(b, t):
    """Return {auxiliary value: word with zero units digit}."""
    good = {}
    for v in range(t):
        w = v
        a = 0
        for j in range(t - 1, 0, -1):
            if w >= j:
                break
            digit, w = divmod(b * w, j)
            a = b * a + digit
        else:
            assert w == 0
            good[v] = b * a
    return good


def direct(b, t, q):
    n = q * b**t - t
    result = {}
    for x in range(n):
        y = x
        for j in range(1, t):
            y = (b*y) % (n+j)
        if (b*y) % (n+t) == 0:
            result[x] = y
    return result


def predicted(b, t, q):
    n = q * b**t - t
    hits = {}
    words = inverse(b, t)
    for v, a in words.items():
        for r in range(b):
            x = q * (a+r) - v
            assert 0 <= x < n and x not in hits
            assert b**t * x // (n+1) == a+r
            if v:
                assert (t-1) * x >= (n+1) * v
            hits[x] = q * b**(t-1) * r
    assert len(hits) == b * len(words)
    assert sum(y > 0 for y in hits.values()) == (b-1) * len(words)
    return hits


def check():
    cases = seeds = lift_cases = 0
    for b in range(2, 17):
        for t in range(2, 20):
            for q in (1, 2, 3, 5, 7):
                if q*b**t > 100_000:
                    continue
                assert direct(b, t, q) == predicted(b, t, q)
                cases += 1
                seeds += q*b**t - t
        for t in range(1, 12):
            for factor in (1, 2, 3):
                j = b**t * factor
                if j+t > 1024:
                    continue
                old = inverse(b, t)
                new = inverse(b, j+t)
                lifted = {factor*(a+r)+v: b**j*(a+r)
                          for v, a in old.items() for r in range(b)}
                assert len(lifted) == b*len(old)
                assert lifted.items() <= new.items()
                if factor == 1:
                    assert new[1] == b**j
                lift_cases += 1
    mean_checks = 0
    for b in range(2, 17):
        primes = [p for p in range(2, b+1) if b%p == 0
                  and all(p%d for d in range(2, p))]
        unit_count = sum(gcd(r, b) == 1 for r in range(1, b))
        coefficient = (sum(gcd(r, b) for r in range(1, b))
                       if len(primes) == 1 else unit_count)
        for length in range(1, 9):
            span = b**length
            if span > 160:
                break
            for start in (length+1, length+11, length+63):
                total = sum(len(inverse(b, t)) for t in range(start, start+span))
                assert b*total >= span*(b+length*coefficient)
                mean_checks += 1
    print(f"{mean_checks} interval checks")
    print(f"{cases} parameter triples, {seeds} seeds, {lift_cases} lift checks")
    for t in (4, 6, 11, 20, 40):
        print(f"b=2, t={t}, admissible values = {list(inverse(2,t))}")
    print("b=2, t=6, q=1, seed -> penultimate state", predicted(2, 6, 1))


if __name__ == "__main__":
    check()

