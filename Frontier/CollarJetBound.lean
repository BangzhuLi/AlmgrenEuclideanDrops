module

public import Frontier.CollarTraceJet

@[expose] public section

/-! Uniform trace control despite degeneration of the graph normal.
The derivative loss is measured against the full inverse cost. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

theorem collar_trace_le_cost (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (z : Model.X n) :
    reciprocalW z ^ 3 * LinearMap.trace ℝ (Model.X n) Q.toLinearMap ≤ inverseCost z Q := by
  have h := trace_le_W_cube_inverseCost hs hu (le_refl ‖z‖)
  have he : W ‖z‖ = W z := by rw [W,W,Real.norm_of_nonneg (norm_nonneg _)]
  rw [he] at h
  rw [reciprocalW,inv_pow,inv_mul_le_iff₀ (pow_pos (W_pos z) _)]
  exact h

theorem collar_hessian_le_cost (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (z : Model.X n) (he : ‖e‖ ≤ 1) :
    reciprocalW z ^ 3 * ‖Q e‖ ≤ inverseCost z Q := by
  have h := slope_hessian_bound hs hu he (le_refl ‖z‖)
  have hh : W ‖z‖ = W z := by rw [W,W,Real.norm_of_nonneg (norm_nonneg _)]
  rw [hh] at h
  rw [reciprocalW,inv_pow,inv_mul_le_iff₀ (pow_pos (W_pos z) _)]
  exact h

theorem collarTrace_bound (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (z : Model.X n) :
    |collarTrace z Q| ≤ 4 * inverseCost z Q := by
  have hr := reciprocalW_pos z
  have hh := collar_hessian_le_cost hs hu z (norm_normal_lt_one z).le
  have ht := collar_trace_le_cost hs hu z
  have hq := inverse_cost_positive hs hu (q := z)
  have h₁ := mul_le_mul_of_nonneg_left
    ((real_inner_le_norm (normal z) (Q (normal z))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_normal_lt_one z).le))
      (pow_nonneg hr.le 3)
  have h₂ := mul_nonneg (pow_nonneg hr.le 3) (hu (normal z))
  rw [real_inner_comm] at h₂
  have ht' : 0 ≤ LinearMap.trace ℝ (Model.X n) Q.toLinearMap := by
    have hp := abs_inner_comp_le_trace hs hu
      (show ‖ContinuousLinearMap.id ℝ (Model.X n)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
      (v := 0) (w := 0) (by simp) (by simp)
    simpa using hp
  have h₃ := mul_nonneg (pow_nonneg hr.le 3) ht'
  unfold collarTrace
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,hh,ht,hq]

theorem collarD_field_bound (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (hd : ‖D‖ ≤ (B:ℝ))
    (hm : 0 ≤ M) (hx : ‖x‖ ≤ M * W z) :
    ‖collarField z - collarInverseD z x D (Q (collarField z))‖ ≤
      1 + (B + M) * inverseCost z Q := by
  have hr := reciprocalW_pos z
  have hh := collar_hessian_le_cost hs hu z (norm_normal_lt_one z).le
  have hf : ‖collarField z‖ ≤ 1 := (collarField_bound z).1.trans
    (pow_le_one₀ hr.le (reciprocalW_le_one _))
  refine (norm_sub_le _ _).trans (add_le_add hf ((collarInverseD_bound hd hx _).trans ?_))
  rw [collarField_normal,_root_.map_smul,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (B:ℝ) + M by positivity))

theorem collarDensity_bound (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (hd : ‖D‖ ≤ (B:ℝ))
    (hm : 0 ≤ M) (hx : ‖x‖ ≤ M * W z)
    (hg : ∀ w, ‖g w‖ ≤ 1) (hg' : ∀ w, ‖fderiv ℝ g w‖ ≤ 2) :
    |collarDensity g y z x D Q| ≤ (4 + 2 * (B + M)) * inverseCost z Q + 2 := by
  rw [collarDensity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,← Real.norm_eq_abs (g _),← Real.norm_eq_abs (fderiv ℝ g _ _)]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (collarTrace_bound hs hu z))
    (((fderiv ℝ g _).le_opNorm _).trans (mul_le_mul (hg' _)
      (collarD_field_bound hs hu hd hm hx) (norm_nonneg _) (by norm_num)))).trans_eq ?_
  ring

end Crossing.Contact
end
