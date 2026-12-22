"""Exact finite sieve for LowTriples.md, equation (1).  Python 3 only.

Bit j in a block starting at r means n = 14*(r+j)-1.
Each mask is periodic with period p bits, so p bytes can be repeated.
The proof that all candidates have 14 dividing n+1 is in LowTriples.md.
"""

from math import isqrt

LIMIT = 10**10
BLOCK_BITS = 1 << 23


def phi(n):
    return (n**7 + 1) // (n + 1)


def mask_periods():
    for p in range(5, 400):
        if p == 7 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        keep = []
        for r in range(p):
            n = (14*r-1) % p
            rhs = (6*phi(n)) % p
            keep.append(any((7*t*(t-1)*(t+n-1)) % p == rhs for t in range(p)))
        # Construct the bytes at each of the p possible starting phases.
        bits = sum(1 << j for j in range(9*p) if keep[j % p])
        period = [(bits >> i).to_bytes((9*p + 7)//8, "little")[:p] for i in range(p)]
        yield sum(keep)/p, p, period


def solution(n):
    # The product is strictly increasing for t >= 2.
    low, high = 2, n*n-n
    rhs = 6*phi(n)
    while low <= high:
        t = (low + high)//2
        lhs = 7*t*(t-1)*(t+n-1)
        if lhs == rhs:
            return t
        if lhs < rhs:
            low = t+1
        else:
            high = t-1
    return None


def sieve(limit):
    masks = sorted(mask_periods())
    survivors = 0
    checked = 0
    last = (limit+1)//14
    for r in range(1, last+1, BLOCK_BITS):
        length = min(BLOCK_BITS, last-r+1)
        candidates = (1 << length)-1
        for _, p, period in masks:
            pattern = period[r % p]
            candidates &= int.from_bytes(pattern*((length+8*p-1)//(8*p)), "little")
            if not candidates or candidates.bit_count() <= 8:
                break
        checked += length
        while candidates:
            low_bit = candidates & -candidates
            j = low_bit.bit_length()-1
            candidates ^= low_bit
            survivors += 1
            n = 14*(r+j)-1
            t = solution(n)
            if t is not None:
                raise ArithmeticError((n, t))
    if checked != last:
        raise ArithmeticError("Block count mismatch")
    print(f"n <= {limit}, r values = {checked}, exact searches = {survivors}, solutions = 0")


if __name__ == "__main__":
    sieve(LIMIT)

