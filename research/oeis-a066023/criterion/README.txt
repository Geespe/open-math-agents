OEIS A066023

The universal conjecture remains open. The main local result is the
theorem A066023Family.cube_divisor in Family.lean. Its proof and the
specialization at 246 are described in A066023-criterion.pdf.

The reduction in oeis-a066023.R4.H1.R2.lean proves an implication to
the exact large-divisor step of R4. Neither new hypothesis is proved.
The original R4 has a separate second step. The file is the complete
submission in https://github.com/lefttosolve2/open-math-agents/pull/217272

Low.lean excludes the six pairs of residues of degrees zero through
three, in the precise sense of its six product divisibility tests.
A066023-distribution.tex is a separate informal proof of an asymptotic
concentration bound. No numerical cutoff or Lean verification is
claimed for that argument.

Verification

Use Lean 4.33.1 with the Mathlib version in google-deepmind/formal-conjectures
at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The two prerequisite
sources in the ZIP are verbatim copies from lefttosolve2/open-math-agents.
The upstream statement has a proof hole. No theorem in our files uses
that unfinished proof.

In a fresh copy of the pinned project with a populated Mathlib cache,
put OMAStatements/ and OMAReductions/ at its root. In Bash from there,
run the commands below, replacing /path/to/results with the extracted
directory. If the Left to Solve checker has already built both imports,
skip the first three commands.

mkdir -p .lake/build/lib/lean/OMAStatements .lake/build/lib/lean/OMAReductions
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a066023.olean OMAStatements/S_oeis_a066023.lean
lake env lean -o .lake/build/lib/lean/OMAReductions/R_oeis_a066023_R4.olean OMAReductions/R_oeis_a066023_R4.lean
lake env lean -DautoImplicit=false /path/to/results/Family.lean
lake env lean -DautoImplicit=false /path/to/results/Low.lean
lake env lean -DautoImplicit=false /path/to/results/oeis-a066023.R4.H1.R2.lean

Family.lean prints its own axiom report. To inspect the other files,
append the appropriate command to a scratch copy.

#print axioms Low7.excludes
#print axioms OMA.R_oeis_a066023_R4_H1_R2.main

For the official local check, put the reduction under reductions/ in
the Left to Solve checkout and run tools/check.sh with OMA_FC set to
the pinned project. The included reduction-verdict.json records that
check. family-audit.txt records a separate local kernel check.

The underlying reductions R1, R3 and R4 are credited in Family.lean.
The original statement is by gblacher2. See LICENSE and NOTICE.
