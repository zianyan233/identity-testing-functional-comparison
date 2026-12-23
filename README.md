# A direct comparison for instance-optimal identity testing

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554464.svg)](https://doi.org/10.5281/zenodo.25554464)

A local research note answering **Open Question 2** in Clément Canonne’s
[COLT 2024 paper](https://proceedings.mlr.press/v247/canonne24a/canonne24a.pdf#page=4).
This is the functional-comparison question, not a characterization of the
exact sample complexity.

Write V(a) for the mass-truncated ℓ^(2/3) quasinorm after removing a maximum,
and B(a) for the inverse Peetre K-functional at level 1−2a. For every
discrete probability vector, 0 < e < 1/2 and 0 < d < 2e, we prove

- V(e) ≤ 2 B(e/4);
- B(e)² ≤ 1 + V(d)²/(2e−d)².

The proof uses a box certificate and support truncation, not a statistical
testing theorem. It applies to countable supports and gives both
cross-comparisons in the source.

| Artifact | Purpose |
|---|---|
| [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Plain proof](PROOF.md) | Full result and two boundary families |
| [Locked target](TARGET.md) · [Referee audit](REVIEW.md) | Published question, prior-work check, and alternate derivations |
| [Lean source](lean/Lane26.lean) · [Build log](lean/build.log) | Six finite analytic kernels, including the clamped first crossing |
| [Python replay](verification/verify.py) · [Log](verification/verify.log) | Exact finite checks and boundary-family replay |

### Reproduce

    python3 verification/verify.py
    ./lean/build.sh
    (cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)

Lean and Mathlib are pinned in the Lean project. A fresh checkout needs
Elan and access to the pinned dependencies. The build script uses the
shared sprint lock for Lake commands; the optional argument is
`--update`. The build log includes the six axiom audits. Lean checks
the finite analytic kernels; the written proof assembles the inequalities
and handles countable domains.

This note has not been externally refereed or submitted.
