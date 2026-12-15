# A direct comparison of the Valiant–Valiant and Blais–Canonne–Gur functionals

Let q = (q₁,q₂,…) be a nonincreasing discrete probability vector, padded with zeros if finite. For a > 0, let R(a) be the shortest prefix **after deletion of q₁** that leaves at most a mass omitted from the remaining coordinates. Put V(a) = (Σ_{i∈R(a)} qᵢ^(2/3))^(3/2). Let K(t) = inf_{q=x+y}(‖x‖₁+t‖y‖₂) and B(a) = inf{t≥0: K(t)≥1−2a}. These are Canonne’s Φ_VV and Φ_BCG on 0 < a < 1/2.

**Theorem.** For 0 < e < 1/2 and 0 < d < 2e,
```
V(e) ≤ 2 B(e/4),
B(e)² ≤ 1 + V(d)²/(2e−d)².
```
In particular, by monotonicity B(e/4) ≤ B(e/18). Setting d=e/16 in the second inequality gives e B(e) ≤ sqrt(1+(16/31)²) max{e,V(e/16)}. These are both cross-comparisons at the parameters in the published question; the proof never invokes a testing result.

## 1. A clamping certificate for B

Given 0 < a < 1/2, write w=1−2a. Choose c>0 so uᵢ=min{1,qᵢ/c} satisfies Σ qᵢuᵢ=w. Existence follows by continuity and the limits 1 and 0 as c tends respectively to 0 and infinity. Domination by qᵢ justifies continuity and those limits even on infinite support. Put t*=‖u‖₂. This is finite and positive: uᵢ≤qᵢ/c and w>0.

For any decomposition q=x+y, Σ qᵢuᵢ≤‖x‖₁+t*‖y‖₂, by 0≤uᵢ≤1 and Cauchy–Schwarz. Conversely, take y=cu and x=q−y≥0. Wherever xᵢ>0, uᵢ=1, so w=‖x‖₁+c(t*)². The cost of this split at t* equals w and the cost at any t<t* is strictly smaller since c t*>0. Thus B(a)=t*. More generally any v∈[0,1] with finite Euclidean norm and Σqᵢvᵢ≥w proves B(a)≤‖v‖₂.

## 2. Round an inverse certificate to a small support

Take u as above for a=e/4. The finite set H={i:uᵢ≥1/2} has size at most 4B(e/4)². Outside H, 1−uᵢ≥1/2; thus q(Hᶜ)≤2Σqᵢ(1−uᵢ)=e. Add index 1 if necessary. The resulting set, without index 1, leaves at most e of the light mass out and contains at most |H| light coordinates. Since the same number of largest light coordinates capture at least as much mass, |R(e)|≤|H|. Finite Hölder gives
```
Σ_{i∈R(e)} qᵢ^(2/3) ≤ |R(e)|^(1/3) (Σ_{i∈R(e)} qᵢ)^(2/3).
```
Raising to 3/2 and using total mass ≤1 gives the first bound, including the empty prefix case.

## 3. Conversely, build an inverse certificate from a truncated quasinorm

Write S=Σ_{i∈R(d)} qᵢ^(2/3) and D=2e−d>0. If S=0, the mass outside index 1 is at most d and its indicator gives B(e)≤1. Otherwise set b=D/S. Keep index 1 and just those i in R(d) whose cube roots rᵢ=qᵢ^(1/3) exceed b. The newly discarded mass is at most Σ_{rᵢ≤b} b rᵢ²≤D, and at most d was already absent. The number of kept light coordinates is at most S/b² = S³/D². Their indicator together with that of index 1 therefore has dot product at least 1−2e with q and squared norm at most 1+V(d)²/D². Apply the box certificate.

## 4. Why the shift and the factor matter

At a fixed e∈(0,1/4), put light mass α∈(e,2e) uniformly on n coordinates and all remaining mass on one heavy coordinate. For large enough n the asserted ordering holds. Then B(e)≤1 since the heavy coordinate alone carries more than 1−2e; V(e)=αm^(3/2)/n with m=ceil(n(1−e/α)), which grows as √n. The first inequality cannot simply use B(e) at the same cutoff.

Conversely for e→0 take α=4e and n=ceil(e^−4). The box minimizer at level 1−2e is 1 on the heavy coordinate and 1/2 on each light coordinate, by the clamping argument with c=2α/n. Thus B(e)=√(1+n/4). But V(e/16)≤4e√n, and e√n≥1. Consequently B(e)/max{1,V(e/16)}≥1/(8e). An inverse-linear loss in e is necessary in the second direction with these normalizations. Neither family claims that the numerical constants are sharp.
