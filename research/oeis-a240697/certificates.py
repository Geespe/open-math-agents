"""Regenerate and compare the two lists that Lean verifies. Python 3.9+."""
from ast import literal_eval
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def lean_list(file, name):
    source = (HERE / file).read_text(encoding="utf-8-sig")
    match = re.search(r"def " + name + r" : List ℕ :=\s*(\[[^]]*\])", source)
    if not match:
        raise ValueError(name)
    return literal_eval(match.group(1))


def prime_table(limit):
    f = bytearray([1]) * (limit + 1)
    f[:2] = bytes(2)
    for i in range(2, isqrt(limit) + 1):
        if f[i]:
            f[i*i::i] = bytes((limit - i*i)//i + 1)
    return f


def coverage():
    """Select increasing gap-six starts, keeping each that adds a new index."""
    limit = 2_000_000
    prime = prime_table(limit)
    bits = bytearray(limit//8 + 1)
    for i in range(2, limit - 5):
        if prime[i] and prime[i+6]:
            bits[i//8] |= 1 << (i % 8)
    mask = int.from_bytes(bits, "little")
    file = "A240697Verified.lean"
    skip = lean_list(file, "exceptions") + lean_list(file, "special")
    need = (((1 << limit) - 1)//3) << 2
    for n in skip:
        need &= ~(1 << (2*n))
    starts = []
    for p in range(2, limit//2 - 5):
        if not (prime[p] and prime[p+6]):
            continue
        hits = need & ((mask >> (p+6)) << (2*(p+6)))
        if hits:
            starts.append(p)
            need ^= hits
        if not need:
            break
    if need or starts != lean_list(file, "starts"):
        raise AssertionError("Coverage or starting list differs")
    print(f"Through {limit//2:,}: {len(starts)} starts, maximum {starts[-1]:,}, list matches")


def check_width(n, bound):
    """Try every prime pair on the left and trial-divide both complements."""
    m = 2*n
    prime = prime_table(max(bound + 6, isqrt(m)))
    divisors = [i for i in range(2, isqrt(m) + 1) if prime[i]]

    def factor(y):
        for d in divisors:
            if d*d > y:
                break
            if y % d == 0:
                return d
        return None

    required = set()
    hits = []
    for p in range(2, bound + 1):
        if not prime[p]:
            continue
        for d in (2, 4, 6):
            if p+d > n or not prime[p+d]:
                continue
            small = [t for t in (factor(m-p), factor(m-p-d)) if t is not None]
            if not small:
                hits.append((p, p+d, m-p-d, m-p))
            elif p < bound:
                required.add(min(small))
    if hits != [(bound, bound+6, m-bound-6, m-bound)]:
        raise AssertionError(hits)
    print(f"n = {n:,}: only tuple with gap <= 6 and p <= {bound:,} is {hits[0]}")
    return sorted(d-2 for d in required)


if __name__ == "__main__":
    coverage()
    check_width(645_706, 47_623)
    indices = check_width(5_288_905_169, 328_061)
    if indices != lean_list("SharpWidth.lean", "divisorsLarge"):
        raise AssertionError("Large divisor list differs")
    print(f"Large case: all {len(indices)} divisor offsets match")
