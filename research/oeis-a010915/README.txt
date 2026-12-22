OEIS A010915  |  Nonrecurrence of E(6,16)

Mapika's complete proof is in proofs/oeis-a010915.lean. The exact
statement by trador01 is in statements/oeis-a010915.lean. Both are
unchanged copies from Left to Solve and its contributor's fork.

https://lefttosolve.com/p/oeis-a010915
https://github.com/lefttosolve2/open-math-agents/pull/166544
https://github.com/Mapika/open-math-agents/blob/54518cab540595b01fad241e9400911d672d475c/research/pisot-e-6-16/nonrecurrence.md

Local verification on 7 December 2026

The project's checker accepted OMA.solution for the exact registered
statement. Its output is in local-verdict.json. The statement file has
a placeholder for the theorem. The proof uses its type and does not
depend on the placeholder. The only axioms reported for the proof are
propext, Classical.choice and Quot.sound. The two warnings in the log
did not prevent acceptance. PR #166544 was still open at verification.

To reproduce, use a prepared open-math-agents checkout with the same
statement, Lean v4.33.1 and the pinned formal-conjectures checkout.
Place the proof in proofs/ and run the following from the repository root.

    bash tools/check.sh proofs/oeis-a010915.lean verdict.json

Proof commit             bf5b6d501ae15a99a3e3a15bf6134871e2c17906
Proof SHA-256            08f7d4c810c680185dfaf82c18550188215e078ec01321cdb37d5471753a31dc
Statement Git blob       e38b1eb3bf774a5e20cd349bc77296e119f89902
tools/check.sh Git blob  6098833f653126b3398d5827a352e3c171291b22
formal-conjectures       9097e2f90e66d2f6244209cb1c07f7120d17ec53

Independent arithmetic check

Codex wrote the exposition in argument.tex and the Python verifier.
The verifier checks both numerical exclusions with integer interval
arithmetic. It has no external dependencies. Run it with Python 3
and compare the output with arithmetic.txt.

    python verify_schur.py

The Lean proof has its own certificate. It does not call Python.
