STATUS: SOLVED

**Exact target:** Open Question 2 of Canonne, COLT 2024, §5. No prior
general direct solution was located in the public-source audit through
15 December 2026. This status applies to the two-way functional comparison
only; it is not a claim about Questions 1 or 3.

**Result:** If V is the Valiant–Valiant truncated quasinorm and B the
Blais–Canonne–Gur inverse K-functional, then for every discrete probability
law, 0 < e < 1/2 and 0 < d < 2e,

- V(e) ≤ 2 B(e/4);
- B(e)² ≤ 1 + V(d)²/(2e−d)².

The full proof appears in [the paper](paper/main.pdf) and [plain text](PROOF.md).
The [adversarial audit](REVIEW.md) derives both comparisons by alternative
arguments and records no unresolved mathematical gaps. It is internal,
not external peer review.

**Verification:** [Python](verification/verify.log) passed 25,420 exact
grid cases plus five scales for each of two non-comparability families.
The [locked Lean/Mathlib build](lean/build.log) succeeded with zero errors
and zero sorry. All six audited finite analytic results depend only on
propext, Classical.choice, and Quot.sound. The build emits module-format
advisories only. Countable extension and prefix bookkeeping are proved in
the paper rather than claimed as Lean results.

The three-page PDF was reopened and each rendered page inspected.
Local artifacts only: no push, repository creation, or email.
