# A177356 checkpoint — 2026-12-21

The exact root target is still `OMA.S_oeis_a177356.main`: for every `b > 1`, `n > 0`, and natural seed, the running-modulus orbit eventually reaches zero. The current frontier has two unresolved R2 leaves, H1 (binary even offsets, odd seeds separated from all even seeds after four steps) and H2 (higher-base seeds with no one-step predecessor).

The existing checked four-visit and window-count lemmas in `A177356AffineVisits.lean` and `A177356WindowCount.lean` give useful upper bounds on repeated visits, but the paper argument still lacks a forced-coalescence lemma. The 2026-12-19 balanced-fiber result likewise gives equal fiber counts only, not a merger with zero. Open PR #322500 remains a 35-line reduction and is not a root proof.

I enumerated the four-step H1 condition exactly for even `n ≤ 512`, `n % 8 != 2`, `z < n` odd. There were 11,535 separated seeds among 160 offsets with at least one such seed; all hit zero within a 20,000-step cap, with maximum observed delay 12,176. At `n = 254`, all 127 odd seeds satisfy the separation condition. These finite results do not establish termination.

The precise missing lemma is a uniform argument that an H1-separated odd seed or H2 no-predecessor seed must eventually hit zero (or force a later merger that reduces to a known seed). The current visit bounds, simultaneous-prefix construction, and balanced fibers do not imply it. The lead attempt was released with reason `missing_lemma` after recording this dead end.
