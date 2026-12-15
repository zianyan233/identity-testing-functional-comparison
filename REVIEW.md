# Adversarial mathematical audit — Lane 26

**Scope.** A second derivation of each comparison, independent of the main proof's rounding and threshold steps, followed by a source and edge-case audit. This is an internal mathematical referee pass, not external peer review. No unresolved mathematical gaps were identified.

## Independent rederivation

**Forward inequality without duality or clamping inversion.** Let t=B(e/4), so K(t)=1−e/2 by the explicit inverse argument (or continuity of K). Set m=ceil(4t²). If q_m=0, the first m−1 coordinates already carry all the mass. Otherwise test K(t) with y_i=min(q_i,q_m), x_i=q_i−y_i, and write M=Σ y_i. Then M≥m q_m and Σy_i²≤q_m M, hence ‖y‖₂≤M/√m. This gives K(t)≤1−M+t M/√m≤1−M/2; so M≤e. Every coordinate strictly after m is unaltered in y, and its total mass is at most M. Retain at most the first m coordinates including the largest. The light prefix has size at most m−1≤4t². Hölder now gives V(e)≤2t. The argument does not assume K's infimum is attained at arbitrary t.

**Reverse inequality via a sorted-tail bound instead of thresholding.** On the light prefix R(d), put S=Σq_i^(2/3). After retaining its m largest coordinates, each remaining cube root is at most sqrt(S/(m+1)) because at least m+1 terms of the sum of squared cube roots are at least as large. The newly removed mass is at most S^(3/2)/sqrt(m+1). For m=floor(S³/(2e−d)²) this is at most 2e−d; if m exhausts R(d) the bound is automatic. The retained indices and the maximum form a set of size at most 1+S³/(2e−d)² and mass at least 1−2e. For every decomposition q=x+y, the mass on that set is at most ‖x‖₁+sqrt(size)‖y‖₂. This proves the same reverse inequality, without inverting K.

## Objections checked

| Objection | Resolution |
|---|---|
| Are these Canonne's two comparisons? | VV lower / BCG upper gives V(e) ≲ max(e,B(e/18)). BCG lower / VV upper gives e B(e) ≲ max(e,V(e/16)). The proof supplies both with constants and uses no statistical bound. The 2019 formulation uses a different inverse parameter, accounted for in TARGET.md. |
| Did monotonicity go in the right direction? | B decreases as the permitted deficit grows. Since e/4 is larger than e/18, the bound by B(e/4) is stronger. |
| What if K is flat? | At w=1−2a strictly between 0 and 1, the cap constructs t with K(t)=w and a split strictly cheaper at every smaller t. For t'>t, reducing c slightly increases the dot product (at least one positive coordinate is unsaturated), while continuity in ℓ² keeps the norm below t'; the new box vector gives K(t')>w. |
| Does adding the maximum cost an extra atom? | The count used for V is only the number of light coordinates. Adding the maximum does not change it. The reverse bound counts the maximum, explaining the additive 1. |
| Countably infinite support? | The cap dot product is dominated by q; finite ℓ² norm follows from u≤q/c. Positive-tolerance prefixes and positive-level box supports are finite. Cauchy–Schwarz applies to signed decompositions. |
| Can ties or exact tail equality break the argument? | The truncation uses ≤ for remaining mass. The upper witness discards equality at the new threshold and charges it to its mass budget. The forward support uses ≥1/2. Any tie ordering gives the same retained masses. |
| Is this an exact testing sample complexity characterization? | No. The two-level examples explain why neither the shift nor the ε loss can simply be dropped. Questions 1 and 3 are not resolved here. |
| What did the executable checks prove? | The rational replay checks only finite fixtures. Lean audits finite-support analytic kernels. Sorting, cutoff bookkeeping, and the extension to countable laws are in the written proof. |

**Disposition:** Pass for the two-way functional comparison. No acceptance by the problem author, journal, or independent human referee is claimed.
