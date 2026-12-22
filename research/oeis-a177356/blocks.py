"""Independent finite checks of the block tests and the bounded small-digit argument."""

from itertools import product


def block(b, m, x, length):
    code = weight = 0
    digits = []
    for j in range(1, length + 1):
        digit, x = divmod(b * x, m + j)
        code = code * b + digit
        weight = weight * b + j * digit
        digits.append(digit)
    return x, code, weight, digits


def check():
    counts = dict(power=0, carry=0, scaled=0, window=0)
    for b, length in product(range(2, 15), range(1, 15)):
        B = b**length
        if B > 90000:
            continue
        a = b - 1
        for x in range(b, B, b):
            y, A, G, ds = block(b, B, x, length)
            assert B * x == B * A + G + y
            assert A <= G and a * (G + length) + 1 <= B + a * A
            if y:
                assert a in ds
                counts["power"] += 1
            if length >= 2:
                y0, A0, _, _ = block(b, B, x, length - 1)
                if y0:
                    assert x == b * (A0 + 1)
                    counts["carry"] += 1
        for p in range(2, 22):
            if (B - 1) % (a * p):
                continue
            m = b * ((B - 1) // (a * p))
            for x in range(b, m, b):
                y, A, G, ds = block(b, m, x, length)
                assert B * x == m * A + G + y
                if y:
                    assert 0 < a * p * (x // b) - A < p
                    counts["scaled"] += 1
                if a == p:
                    _, _, _, more = block(b, m + length, y, length + 2)
                    k = a * a * (x // b) - A
                    assert min(ds + more) < k < max(ds + more)
                    if b == 3:
                        assert set(ds + more) == {0, 1, 2} and ds.count(1) % 2 == 1
                    counts["window"] += 1
    return counts


if __name__ == "__main__":
    print(check())
