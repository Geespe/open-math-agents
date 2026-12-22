OEIS A066023 — partial results, 7 December 2026

For n > 1, a(n) is the least natural m for which (m^7+1)/(n^7+1)
is an integer greater than one. The conjecture is a(n)=n^3. The cube
always qualifies because its quotient is n^14-n^7+1. The problem is
to exclude every m strictly between n and n^3. That step is open.

A verified value
----------------
a(169112377) = 4836444202605358475926633.

MixedCase.lean proves this value from the project's definition.
Two prime divisors of n^7+1 suffice for the proof. Each admits seven
residues for m. Their product exceeds n^3, and only n and n^3 among
the 49 Chinese remainder representatives lie in [0,n^3].

verify_mixed.py gives a separate check with the Python standard library.
Run "python verify_mixed.py" from this directory. It certifies the full
factorization and checks all 117649 seventh roots of -1 modulo n^7+1.

Restrictions on possible counterexamples
-----------------------------------------
RootDigits.lean proves a test for a signed base -n representation.
Write -m=P(-n) with P in Z[X] of degree below seven. Reduce P^7-1
modulo X^7-1. For any interior pair, at least one coefficient of the
remainder must have absolute value at least n.

RealDigits.lean covers m=A(n^2+1)+Bn for signed integer coefficients.
If n<m and n^7+1 divides m^7+1, then
  n^6-n^5+n^4-n^3+n^2-n+1 <= ((2|A|+|B|)^7+1)^3.

PolynomialFamilies.md proves that no fixed monic integer polynomial
base N and integer polynomial M can produce infinitely many interior
pairs. It also treats other leading coefficients and degree conditions.
PolynomialFiber.lean formalizes the divisibility N+1 | M+1 needed in
the monic case. The trace argument is given in the mathematical note.

PrimeFactors.md proves a finiteness result using Zheng Xiao's estimates
for greatest common divisors of almost S-units. For any fixed finite set
of primes S there is a positive delta such that, outside finitely many
interior pairs, the prime-power part of nm outside S exceeds n^delta.
The argument gives no cutoff for the exceptions.

The Lean files use Lean 4.33.1 with the project's pinned Mathlib.
MixedCase.lean also imports OMAStatements.S_oeis_a066023.
