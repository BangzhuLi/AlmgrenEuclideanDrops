module

public import LiMath.Aggregation
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

open Finset
namespace Crossing
variable {ι : Type*}

/-- Trace versus determinant, including the empty family. -/
theorem trace_ge_card (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hp : ∏ i ∈ s, w i = 1) :
    (s.card : ℝ) ≤ ∑ i ∈ s, w i := by
  classical
  by_contra! h
  obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp at h
  let t := (s.card : ℝ) - ∑ j ∈ s, w j
  have ht : 0 < t := sub_pos.mpr h
  let v := Function.update w i (w i + t)
  have hv : ∀ j ∈ s, 0 ≤ v j := by
    intro j hj
    by_cases e : j = i
    · subst j
      simpa [v] using (add_pos (hw i hi) ht).le
    · simpa [v, e] using (hw j hj).le
  have hsum : (∑ j ∈ s, v j) ≤ (s.card : ℝ) := by
    dsimp only [v]
    rw [sum_update_of_mem hi]
    have hsame := sum_update_of_mem hi w (w i)
    rw [Function.update_eq_self] at hsame
    dsimp only [t]
    linarith
  have hb := LiMath.Aggregation.normalized_amgm s v hv hsum
  dsimp only [v] at hb
  rw [prod_update_of_mem hi] at hb
  have hsame := prod_update_of_mem hi w (w i)
  rw [Function.update_eq_self, hp] at hsame
  have hrest : 0 < ∏ j ∈ s \ {i}, w j := by
    by_contra! hzero
    have hz := mul_nonpos_of_nonneg_of_nonpos (hw i hi).le hzero
    linarith
  linarith [mul_pos ht hrest]

/-- R22 §5, in a basis of M. The d are Rayleigh quotients, not eigenvalues of L. -/
theorem spectral_comparison (s : Finset ι) (w d : ι → ℝ) (b c : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hp : ∏ i ∈ s, w i = 1)
    (hd : ∀ i ∈ s, b ≤ d i) (hb : 0 ≤ b) (hc : 0 ≤ b + c) :
    0 ≤ b * ((∑ i ∈ s, (w i)⁻¹) - s.card) ∧
    0 ≤ (b + c) * ((∑ i ∈ s, w i) - s.card) ∧
    b * ((∑ i ∈ s, (w i)⁻¹) - s.card) + (b + c) * ((∑ i ∈ s, w i) - s.card) ≤
      ∑ i ∈ s, (d i * ((w i)⁻¹ - 1) + (d i + c) * (w i - 1)) := by
  have hwi : ∀ i ∈ s, 0 < (w i)⁻¹ := fun i hi => inv_pos.mpr (hw i hi)
  have hpi : ∏ i ∈ s, (w i)⁻¹ = 1 := by
    rw [prod_inv_distrib, hp, inv_one]
  have hs := trace_ge_card s w hw hp
  have hsi := trace_ge_card s (fun i => (w i)⁻¹) hwi hpi
  have he := mul_nonneg hc (sub_nonneg.mpr hs)
  have hpoint : ∀ i ∈ s, b * ((w i)⁻¹ - 1) + (b + c) * (w i - 1) ≤
      d i * ((w i)⁻¹ - 1) + (d i + c) * (w i - 1) := by
    intro i hi
    have hw' := hw i hi
    have hsq : 0 ≤ w i + (w i)⁻¹ - 2 := by
      have hm := mul_inv_cancel₀ hw'.ne'
      apply nonneg_of_mul_nonneg_left _ hw'
      nlinarith [sq_nonneg (w i - 1)]
    linarith [mul_nonneg (sub_nonneg.mpr (hd i hi)) hsq]
  have h := sum_le_sum hpoint
  have ht : (∑ i ∈ s, (b * ((w i)⁻¹ - 1) + (b + c) * (w i - 1))) =
      b * ((∑ i ∈ s, (w i)⁻¹) - s.card) + (b+c) * ((∑ i ∈ s, w i) - s.card) := by
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_sub_distrib, sum_sub_distrib]
    simp
  rw [ht] at h
  exact ⟨mul_nonneg hb (sub_nonneg.mpr hsi), he, h⟩

end Crossing
