module

public import Frontier.LayerBudgetNorm

@[expose] public section

/-! Weighted derivative budget for every symmetric nonnegative Hessian.
The estimate follows by testing against the rank-one map v ↦ D(v) z and
does not need a determinant or an inverse. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


theorem layer_budget_direction (hA : 0 ≤ A)
    (hD : ∀ v, |D v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) (v : Model.X n) :
    |D v * inner ℝ (normal q) v| ≤ A * inner ℝ (fderiv ℝ normal q v) v := by
  let e := ‖v‖^2 - inner ℝ (normal q) v ^2
  have hr := reciprocalW_pos q
  have hv : reciprocalW q * |inner ℝ (normal q) v| ≤ Real.sqrt e := by
    have hl := abs_real_inner_le_norm (normal q) v
    have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,mul_pow] at hh
    have hv' := mul_le_of_le_one_left (norm_nonneg v) (norm_normal_lt_one q).le
    have h := pow_le_pow_left₀ (abs_nonneg _) (hl.trans hv') 2
    rw [sq_abs] at h
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs]
    unfold e
    linarith only [hh,mul_le_mul_of_nonneg_left h (sq_nonneg (reciprocalW q)),
      congrArg (fun t => t * ‖v‖^2) (reciprocalW_sq q)]
  have he : 0 ≤ e := by
    have hh := (abs_real_inner_le_norm (normal q) v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (norm_normal_lt_one q).le)
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h
    exact sub_nonneg.mpr h
  have hn : inner ℝ (fderiv ℝ normal q v) v = reciprocalW q * e := by
    rw [(normal_deriv q).fderiv]
    change inner ℝ ((W q)⁻¹ • Crossing.Jacobian.bend q v) v = _
    rw [real_inner_smul_left,Crossing.Jacobian.bend_apply,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    unfold reciprocalW e
    ring
  rw [abs_mul,hn]
  refine (mul_le_mul_of_nonneg_right (hD v) (abs_nonneg _)).trans ?_
  calc
    _ = (A * reciprocalW q * Real.sqrt e) * (reciprocalW q * |inner ℝ (normal q) v|) := by
      unfold e
      ring
    _ ≤ (A * reciprocalW q * Real.sqrt e) * Real.sqrt e :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = A * (reciprocalW q * e) := by
      rw [mul_assoc,← sq,Real.sq_sqrt he,mul_assoc]

private theorem layer_budget_one_side (hU : U.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ inner ℝ (U v) v)
    (ht : ∀ v, D v * inner ℝ (normal q) v ≤ A * inner ℝ (fderiv ℝ normal q v) v) :
    D (U (normal q)) ≤ A * inverseCost q U := by
  let R := D.toLinearMap.smulRight (normal q)
  have ha (v : Model.X n) :
      0 ≤ inner ℝ ((A • (fderiv ℝ normal q).toLinearMap - R) v) v := by
    change 0 ≤ inner ℝ (A • fderiv ℝ normal q v - (D v) • normal q) v
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    exact sub_nonneg.mpr (ht v)
  have h := Crossing.MetricOT.trace_test_nonneg _ U.toLinearMap ha hU hp
  have hR : R * U.toLinearMap = (D.toLinearMap.comp U.toLinearMap).smulRight (normal q) := rfl
  rw [sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,hR,
    LinearMap.trace_smulRight,sub_nonneg] at h
  exact h

theorem layer_budget_derivative (hU : U.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ inner ℝ (U v) v) (hA : 0 ≤ A)
    (hD : ∀ v, |D v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) :
    |D (U (normal q))| ≤ A * inverseCost q U := by
  have h := layer_budget_direction hA hD
  refine abs_le.mpr ⟨?_,layer_budget_one_side hU hp (fun v => (abs_le.mp (h v)).2)⟩
  have hh := layer_budget_one_side (D := -D) (q := q) (A := A) hU hp (fun v => by
    change -(D v) * inner ℝ (normal q) v ≤ _
    rw [neg_mul]
    exact neg_le.mp (abs_le.mp (h v)).1)
  exact neg_le.mp hh

end Crossing.Contact
end
