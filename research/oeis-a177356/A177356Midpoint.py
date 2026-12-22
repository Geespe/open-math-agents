"""Integer replay for the finite assertions in A177356Midpoint.md.

Run with Python 3.10 or later. No external packages are required.
"""
from math import gcd


def walk(b, m, x, steps):
    digits = []
    for j in range(1, steps + 1):
        digit, x = divmod(b * x, m + j)
        digits.append(digit)
        if not x:
            break
    return digits, x


def example_check():
    assert walk(2, 15, 1, 9) == ([0, 0, 0, 0, 1, 1, 0, 0, 1], 0)
    assert walk(2, 1, -1, 1) == ([-1], 0)
    assert walk(4, 170, 4, 5) == ([0, 0, 1, 1, 3], 107)


def midpoint_tests():
    total = survived = 0
    for b in range(3, 71):
        for length in range(2, 17, 2):
            m = b * (b**length - 1) // (2 * (b - 1))
            if m > 400_000:
                continue
            horizon = 2 * length + 1 if b % 2 else length + 1
            # All possible incoming residues, including an unrestricted seed at M-1.
            for x in range(0, m, gcd(b, m)):
                total += 1
                if not x:
                    continue
                digits, y = walk(b, m, x, length)
                assert y > length
                code = 0
                for digit in digits:
                    code = code * b + digit
                assert 2 * (b - 1) * x == b * (code + 1)
                more, end = walk(b, m + length, y, horizon - length)
                if end:
                    survived += 1
                    digits.extend(more)
                    assert 2 * min(digits) < b - 1 < 2 * max(digits)
    print("Incoming states and positive endpoints", total, survived)


def gap_tests():
    total = 0
    for b in range(2, 16):
        a = b - 1
        for c in range(a):
            for q in range(b * c + 1, (c + 1) * a + 1):
                for length in range(1, 6):
                    B = b**length
                    for m in range(1, 1501):
                        if (q * m + b * c) % (b * B):
                            continue
                        rhs = a * q * length + a * b + b * ((c + 1) * a - q) * (B - 1)
                        for x in range(gcd(b, m), m, gcd(b, m)):
                            total += 1
                            _, y = walk(b, m, x, length)
                            assert y > length and a * q * y >= rhs
    print("Protected interval checks", total)


def sharpness_tests():
    even = odd = 0
    for b in range(3, 81):
        a = b - 1
        for length in range(4, 129):
            m, rem = divmod(b * (b**length - 1), 2 * a)
            if b % 2 == 0:
                assert not rem
                h = b // 2
                x = h**2
                assert x % gcd(b, m) == 0
                digits, y = walk(b, m, x, length + 1)
                assert y > 0
                assert digits == [0] * (length - 2) + [h - 1, h - 1, a]
                even += 1
            elif length % 4 == 0:
                assert not rem and m % (2*b) == 0
                x = m // 2
                h = a // 2
                k = 0
                while b**(k+1) * (2*a*length - b) + b < a * (m + length + 1):
                    k += 1
                digits, y = walk(b, m, x, length + k)
                assert y > 0
                assert digits == [h] * (length - 1) + [h - 1] + [h] * k
                odd += 1
    print("Even and odd examples", even, odd)


if __name__ == "__main__":
    example_check()
    midpoint_tests()
    sharpness_tests()
    gap_tests()

