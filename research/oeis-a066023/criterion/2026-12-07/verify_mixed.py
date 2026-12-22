"""Verify OEIS A066023 at n = 169112377 by enumerating all modular roots.

Run with Python 3.8 or later. Only the standard library is required.
"""

from itertools import product
from math import gcd, isqrt, prod


N = 169112377
LINEAR_PRIMES = (2, 31, 43, 229, 277)
CYCLOTOMIC_PRIMES = (2437, 261031, 257163691, 5008745205680497, 28547373318029497)

# For each large p, the following list factors p - 1 into small primes.
LUCAS_FACTORS = {
    5008745205680497: (2, 2, 2, 2, 3, 7, 89821, 165963191),
    28547373318029497: (2, 2, 2, 3, 3, 7, 23, 31, 43, 79, 229, 102121),
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def prime_by_trial_division(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def verify_prime(p):
    if p not in LUCAS_FACTORS:
        check(prime_by_trial_division(p), f"Composite factor {p}")
        return

    factors = LUCAS_FACTORS[p]
    check(prod(factors) == p - 1, f"Incomplete factorization of {p} - 1")
    check(all(prime_by_trial_division(q) for q in set(factors)), "Composite Lucas factor")
    # Such a witness has multiplicative order p - 1, so the unit group
    # modulo p has at least p - 1 elements. This implies p is prime.
    for witness in range(2, 100):
        if pow(witness, p - 1, p) == 1 and all(
            pow(witness, (p - 1) // q, p) != 1 for q in set(factors)
        ):
            return
    raise ValueError(f"No Lucas witness for {p}")


def seventh_roots_of_minus_one(p):
    if p in LINEAR_PRIMES:
        # Exhaust all residues for the small factors, including the seven
        # possibilities modulo 43.
        return [r for r in range(p) if pow(r, 7, p) == p - 1]

    # The seven distinct verified values exhaust the roots of a degree-7
    # polynomial over the field F_p.
    roots = sorted({-pow(-N, i, p) % p for i in range(7)})
    check(len(roots) == 7, f"Repeated roots modulo {p}")
    check(all(pow(r, 7, p) == p - 1 for r in roots), f"Invalid root modulo {p}")
    return roots


def main():
    modulus = N**7 + 1
    primes = LINEAR_PRIMES + CYCLOTOMIC_PRIMES
    check(len(set(primes)) == len(primes), "The modulus must be squarefree")
    check(prod(LINEAR_PRIMES) == N + 1, "Incorrect linear factorization")
    check(prod(primes) == modulus, "Incorrect full factorization")
    check(max(CYCLOTOMIC_PRIMES) < N**3, "Unexpected large factor")
    for p in primes:
        verify_prime(p)

    root_lists = [seventh_roots_of_minus_one(p) for p in primes]
    # Each CRT coefficient is 1 modulo its own prime and 0 modulo all others.
    weights = []
    for p in primes:
        complement = modulus // p
        check(gcd(complement, p) == 1, "CRT moduli are not coprime")
        weights.append(complement * pow(complement, -1, p))
    summands = [
        [r * w % modulus for r in roots] for roots, w in zip(root_lists, weights)
    ]
    count = 0
    first_above_n = modulus
    found_n = False
    for terms in product(*summands):
        r = sum(terms) % modulus
        check(pow(r, 7, modulus) == modulus - 1, "Incorrect CRT reconstruction")
        count += 1
        found_n |= r == N
        if N < r < first_above_n:
            first_above_n = r
    check(count == 7**6, "Unexpected number of roots")
    check(found_n and first_above_n == N**3, "Minimality check failed")
    print(f"n = {N}")
    print(f"All {count} roots modulo n^7 + 1 checked.")
    print(f"Least root greater than n = {first_above_n} = n^3.")


if __name__ == "__main__":
    main()
