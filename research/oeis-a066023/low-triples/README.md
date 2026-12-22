# A066023 research notes

The [conjecture](https://oeis.org/A066023) remains open. These files record partial results on the strict interval between n and its cube.

- [Low triples](LowTriples.md) proves a reduction to a genus-four equation for a subset of the integral slopes. [LowTriples.lean](LowTriples.lean) checks the arithmetic reduction and its converse. The finite [sieve](check_low_range.py) tests that equation through 10 billion. The [discriminant certificate](check_discriminants.py) covers the four triples for any nonzero rational coefficient.
- [Curve bounds](CurveBounds.md) distinguishes results on a fixed curve from global conclusions conditional on Theorem A of the cited preprint. [PolynomialGap.lean](PolynomialGap.lean) and [FiberBounds.lean](FiberBounds.lean) check the polynomial degree bound and selected trace inequalities.

## Reproducing the checks

With Python 3 and SymPy installed, run `python check_discriminants.py` and `python check_low_range.py` from this folder. The latter needs only the standard library.

The Lean files were checked with Lean 4.33.1 and the Mathlib version pinned by the formal-conjectures checkout for this project. From the project root, copy [the upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a066023.lean) to `OMAStatements/S_oeis_a066023.lean` in that Lean project if the module has not yet been staged. Build the statement module with `lake build OMAStatements.S_oeis_a066023` after configuring the OMAStatements library as in the project's check script. Run `lake env lean` on each of the three Lean files there, using its full path. The imported conjecture is never used to prove these lemmas. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
