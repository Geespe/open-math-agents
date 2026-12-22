"""Exhaustive checks for RumorRuns. Only Python 3 is required."""
from collections import Counter
from itertools import product


def cost(b, n, word):
    total = 0
    for i, d in enumerate(word, 1):
        total = b*total + (n+i)*d
    return total


def safe(b, n, word, c):
    run = 0
    for j, d in enumerate(word, 1):
        run = run+1 if d == b-1 else 0
        if c*b**run > (b-1)*(n+j)+b:
            return False
    return c <= (b-1)*n+b


def ordinary(b, n, x, t):
    for m in range(n+1, n+t+1):
        x = b*x % m
    return x


def exhaust():
    words = cases = missing = 0
    for b, limit in ((2, 14), (3, 9), (4, 7), (5, 6), (6, 6), (7, 5)):
        for n in range(1, 21):
            for t in range(limit+1):
                actual = {x for x in range(n) if ordinary(b, n, x, t) == 0}
                weak, strong, raw = Counter(), set(), set()
                for w in product(range(b), repeat=t):
                    words += 1
                    x, rem = divmod(cost(b, n, w), b**t)
                    if rem or x >= n:
                        continue
                    raw.add(x)
                    if safe(b, n, w, b):
                        weak[x] += 1
                    if safe(b, n, w, 2*b-1):
                        strong.add(x)
                assert actual == set(weak) == strong, (b, n, t, actual, weak, strong)
                for x in range(1, n):
                    v, visits = x, 0
                    for m in range(n+1, n+t+1):
                        v = (b*v-1) % m + 1
                        visits += v == m
                    assert visits == weak[x], (b, n, t, x, visits, weak[x])
                missing += len(raw-actual)
                cases += n
    print(words, "words,", cases, "seed/deadline tests,", missing,
          "false positives from the unrestricted price")


def sharp(b, e):
    # e = 1 mod b makes m+1 divisible by b
    s = (b**e-1)//(b-1)-1
    r = s+e-1
    M = b**e*((b**s-1)//(b-1))-1
    m = M-r
    n, x = m-1, (m+1)//b
    assert m % b == b-1 and 0 < x < n
    w = (0,) + (b-1,)*r + (b-2,) + (b-1,)*s
    assert cost(b, n, w) == b**len(w)*x
    assert ordinary(b, n, x, len(w)) == b
    assert safe(b, n, w, b-1) and not safe(b, n, w, b)
    assert (b-1)*M+b == b**(r+1)+1-b**e
    print("boundary example (b, e, t)", b, e, len(w))

def examples():
    for b, n, digits in ((2, 23, "00001000111110010011011"), (3, 10, "00122202")):
        w = tuple(map(int, digits))
        assert cost(b, n, w) == b**len(w)
        assert not safe(b, n, w, b)
        assert ordinary(b, n, 1, len(w)) != 0
        print("b, n, t, endpoint", b, n, len(w), ordinary(b, n, 1, len(w)))
    for b in range(2, 21):
        for r in range(1, 51):
            m = ((2*b-1)*b**r-b)//(b-1)
            n = m-r
            w = (b-1,)*r
            assert ordinary(b, n, n-1, r) == 0
            assert safe(b, n, w, 2*b-1)
            assert not safe(b, n, w, 2*b)


if __name__ == "__main__":
    examples()
    exhaust()
    for base, exponent in ((2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 7), (4, 5), (5, 6)):
        sharp(base, exponent)

