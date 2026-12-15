import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Lane26

variable {ι : Type*}

def mass (s : Finset ι) (q : ι → ℝ) : ℝ := ∑ i ∈ s, q i
def sqSize (s : Finset ι) (u : ι → ℝ) : ℝ := ∑ i ∈ s, u i ^ 2
def dot (s : Finset ι) (q u : ι → ℝ) : ℝ := ∑ i ∈ s, q i * u i
def vvSq (s : Finset ι) (r : ι → ℝ) : ℝ := (∑ i ∈ s, r i ^ 2) ^ 3

/-- A box-constrained vector of Euclidean norm at most t certifies K_q(t) ≥ q·u. -/
theorem dot_le_cost (s : Finset ι) (q a b u : ι → ℝ) (t : ℝ)
    (hq : ∀ i, q i = a i + b i) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (ht : √(sqSize s u) ≤ t) :
    dot s q u ≤ (∑ i ∈ s, |a i|) + t * √(sqSize s b) := by
  unfold dot
  simp only [hq, add_mul, sum_add_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    calc a i * u i ≤ |a i| * u i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hu i).1
         _ ≤ |a i| := by
            simpa using mul_le_mul_of_nonneg_left (hu i).2 (abs_nonneg (a i))
  · exact (Real.sum_mul_le_sqrt_mul_sqrt s b u).trans (by
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))

/-- Explicit clamping provides a matching primal decomposition, at any scale c>0. -/
theorem clamp_cost (s : Finset ι) (q : ι → ℝ)
    (c : ℝ) (hc : 0 < c) :
    let u := fun i => min 1 (q i / c)
    let a := fun i => q i - c * u i
    dot s q u = (∑ i ∈ s, |a i|) + √(sqSize s u) * √(sqSize s (fun i => c * u i)) := by
  dsimp only
  let u := fun i => min 1 (q i / c)
  change dot s q u = (∑ i ∈ s, |q i - c * u i|) + _ * _
  have hsq : sqSize s (fun i => c * u i) = c ^ 2 * sqSize s u := by
    unfold sqSize
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hn : 0 ≤ sqSize s u := sum_nonneg fun _ _ => sq_nonneg _
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hx : √(sqSize s u) * (c * √(sqSize s u)) = c * sqSize s u := by
    rw [← mul_assoc, mul_comm (√(sqSize s u)) c, mul_assoc, ← sq, Real.sq_sqrt hn]
  rw [hx]
  unfold dot sqSize
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [u]
  by_cases hi : q i ≤ c
  · rw [min_eq_right ((div_le_iff₀ hc).2 (by simpa))]
    have he : c * (q i / c) = q i := by field_simp
    rw [he, sub_self, abs_zero, zero_add, pow_two, ← mul_assoc, he]
  · rw [min_eq_left ((le_div_iff₀ hc).2 (by simpa using (le_of_not_ge hi))), mul_one,
      mul_one, one_pow, mul_one, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hi))]
    ring

/-- K_q(t) ≥ w is equivalent to this lower bound for every split. -/
def atLevel (s : Finset ι) (q : ι → ℝ) (w t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ a b : ι → ℝ, (∀ i, q i = a i + b i) →
    w ≤ (∑ i ∈ s, |a i|) + t * √(sqSize s b)

/-- At the clamped level w>0 the explicit Euclidean norm is the first crossing. -/
theorem clamp_first_crossing (s : Finset ι) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (c : ℝ) (hc : 0 < c) :
    let u := fun i => min 1 (q i / c)
    let w := dot s q u
    0 < w → IsLeast {t : ℝ | atLevel s q w t} (√(sqSize s u)) := by
  intro u w hw
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i =>
    ⟨le_min zero_le_one (div_nonneg (hq i) hc.le), min_le_left _ _⟩
  constructor
  · change atLevel s q w (√(sqSize s u))
    exact ⟨Real.sqrt_nonneg _, fun a b hab => dot_le_cost s q a b u _ hab hu le_rfl⟩
  · intro t h
    change atLevel s q w t at h
    let b := fun i => c * u i
    let a := fun i => q i - b i
    have he : ∀ i, q i = a i + b i := fun i => by dsimp [a]; ring
    have hcap : w = (∑ i ∈ s, |a i|) + √(sqSize s u) * √(sqSize s b) :=
      clamp_cost s q c hc
    have hn : 0 < √(sqSize s b) := by
      have hx : 0 < √(sqSize s u) := by
        have hx := Real.sum_mul_le_sqrt_mul_sqrt s q u
        change w ≤ √(sqSize s q) * √(sqSize s u) at hx
        by_contra! h
        exact (not_lt_of_ge (hx.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h))) hw
      have he : sqSize s b = c ^ 2 * sqSize s u := by
        unfold sqSize
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        dsimp [b]
        ring
      rw [he, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      exact mul_pos hc hx
    have hh := h.2 a b he
    rw [hcap] at hh
    exact le_of_mul_le_mul_right (le_of_add_le_add_left hh) hn

/-- A dense high-mass box certificate rounds to a small high-mass support. -/
theorem round_half [DecidableEq ι] (s : Finset ι) (q u : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    let H := s.filter (fun i => (1/2 : ℝ) ≤ u i)
    (H.card : ℝ) ≤ 4 * sqSize s u ∧ mass (s \ H) q ≤ 2 * (mass s q - dot s q u) := by
  intro H
  have subH : H ⊆ s := filter_subset _ _
  constructor
  · calc (H.card : ℝ) = ∑ _i ∈ H, (1 : ℝ) := by simp
         _ ≤ ∑ i ∈ H, 4 * u i ^ 2 := by
            apply sum_le_sum
            intro i hi
            have hhalf : (1/2 : ℝ) ≤ u i := (mem_filter.mp hi).2
            nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ u i + 1/2 by linarith)]
         _ ≤ 4 * sqSize s u := by
            rw [sqSize, mul_sum]
            exact sum_le_sum_of_subset_of_nonneg subH (by intro i _ _; positivity)
  · have he : mass s q - dot s q u = ∑ i ∈ s, q i * (1 - u i) := by
      unfold mass dot
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [he, mul_sum]
    calc mass (s \ H) q ≤ ∑ i ∈ s \ H, 2 * (q i * (1 - u i)) := by
          apply sum_le_sum
          intro i hi
          have hm := mem_sdiff.mp hi
          have hh : u i < 1/2 := lt_of_not_ge fun hh => hm.2 (mem_filter.mpr ⟨hm.1, hh⟩)
          nlinarith [mul_nonneg (hq i) (show 0 ≤ 1 - 2 * u i by linarith)]
         _ ≤ ∑ i ∈ s, 2 * (q i * (1 - u i)) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset
              (fun i _ _ => by have := hq i; have := (hu i).2; positivity)

/-- Squared quasinorm bound: ||r³||_(2/3)^2 ≤ |s| (∑ r³)^2. -/
theorem vv_support (s : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    vvSq s r ≤ (s.card : ℝ) * (mass s (fun i => r i ^ 3)) ^ 2 := by
  let A := ∑ i ∈ s, r i ^ 2
  let B := ∑ i ∈ s, r i
  let C := ∑ i ∈ s, r i ^ 3
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : B ^ 2 ≤ (s.card : ℝ) * A := by
    simpa [A, B] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) r
  let f := fun i => Real.sqrt (r i)
  let g := fun i => r i * f i
  have ha : (∑ i ∈ s, f i * g i) = A := by
    apply sum_congr rfl
    intro i _
    dsimp [f, g]
    linear_combination r i * Real.sq_sqrt (hr i)
  have hb : (∑ i ∈ s, f i ^ 2) = B := sum_congr rfl (fun i _ => Real.sq_sqrt (hr i))
  have hc : (∑ i ∈ s, g i ^ 2) = C := by
    apply sum_congr rfl
    intro i _
    dsimp [g, f]
    linear_combination r i ^ 2 * Real.sq_sqrt (hr i)
  have h₂ := sum_mul_sq_le_sq_mul_sq s f g
  rw [ha, hb, hc] at h₂
  change A ^ 3 ≤ (s.card : ℝ) * C ^ 2
  rcases eq_or_lt_of_le hA with hz | hp
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    positivity
  · have h₃ := pow_le_pow_left₀ (sq_nonneg A) h₂ 2
    apply le_of_mul_le_mul_left _ hp
    calc A * A ^ 3 = (A ^ 2) ^ 2 := by ring
         _ ≤ (B * C) ^ 2 := h₃
         _ = B ^ 2 * C ^ 2 := by ring
         _ ≤ ((s.card : ℝ) * A) * C ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
         _ = A * ((s.card : ℝ) * C ^ 2) := by ring

/-- Thresholding the cube roots drops at most b∑r² mass, using at most ∑r²/b² cells. -/
theorem trim_threshold [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) (b : ℝ)
    (hb : 0 ≤ b) :
    let H := s.filter (fun i => b < r i)
    mass (s \ H) (fun i => r i ^ 3) ≤ b * (∑ i ∈ s, r i ^ 2) ∧
      (H.card : ℝ) * b ^ 2 ≤ ∑ i ∈ s, r i ^ 2 := by
  intro H
  constructor
  · unfold mass
    rw [mul_sum]
    calc ∑ i ∈ s \ H, r i ^ 3 ≤ ∑ i ∈ s \ H, b * r i ^ 2 := by
          apply sum_le_sum
          intro i hi
          have hm := mem_sdiff.mp hi
          have hle : r i ≤ b := le_of_not_gt fun hh => hm.2 (mem_filter.mpr ⟨hm.1, hh⟩)
          nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (r i))]
         _ ≤ ∑ i ∈ s, b * r i ^ 2 := sum_le_sum_of_subset_of_nonneg sdiff_subset
             (fun _ _ _ => by positivity)
  · calc (H.card : ℝ) * b ^ 2 = ∑ _i ∈ H, b ^ 2 := by simp
         _ ≤ ∑ i ∈ H, r i ^ 2 := sum_le_sum fun i hi =>
            pow_le_pow_left₀ hb (mem_filter.mp hi).2.le 2
         _ ≤ ∑ i ∈ s, r i ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
             (fun _ _ _ => by positivity)

#print axioms dot_le_cost
#print axioms clamp_cost
#print axioms clamp_first_crossing
#print axioms round_half
#print axioms vv_support
#print axioms trim_threshold

end Lane26
