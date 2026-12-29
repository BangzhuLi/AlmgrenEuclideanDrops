module

public import Frontier.LayerWeight
public import Frontier.MollSequence
public import Frontier.TubeMoll

@[expose] public section

/-! Scalar projection of the existing vector mollifier, with control by
a local bound holding only at almost every slope. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {q p x y z v e : Model.X n}
  {A C r : ℝ} {s k : Model.X n → ℝ} {L : ℝ≥0}


theorem layer_average_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : Model.X n → Y} (P : Y →L[ℝ] ℝ)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (x : Model.X n)
    (hi : Integrable (fun z => k z • F (x - r • z)) volume)
    (hc : ∀ᵐ q ∂volume, ‖x-q‖ ≤ 1 → |P (F q)| ≤ C) :
    |P (∫ z, k z • F (x - r • z))| ≤ C := by
  have hb : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi' : Integrable k volume := hk.integrable_of_hasCompactSupport hb
  have ha : ∀ᵐ z ∂volume, ‖x-(x - r • z)‖ ≤ 1 → |P (F (x - r • z))| ≤ C :=
    ae_affine_sub_smul (S := {q | ‖x-q‖ ≤ 1 → |P (F q)| ≤ C}) hc x hr.ne'
  rw [← P.integral_comp_comm hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi'.mul_const C) ?_).trans_eq ?_
  · filter_upwards [ha] with z hz
    rw [map_smul,norm_smul,Real.norm_of_nonneg (hp z),Real.norm_eq_abs]
    by_cases h : k z = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    apply hz
    have hz' : ‖z‖ < 1 := by simpa using (hs h)
    rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans hz'.le
  · rw [integral_mul_const,hm,one_mul]

def layerLift (e : Model.X n) (s : Model.X n → ℝ) : Model.X n → Model.X n :=
  fun x => s x • e

theorem layerLift_lip (he : ‖e‖ = 1) (hL : LipschitzWith L s) :
    LipschitzWith L (layerLift e s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,layerLift,layerLift,← sub_smul,norm_smul,he,mul_one,← dist_eq_norm]
  exact hL.dist_le_mul x y

theorem layerLift_proj (he : ‖e‖ = 1) (s : Model.X n → ℝ) :
    (innerSL ℝ e) ∘ (layerLift e s) = s := by
  funext x
  change inner ℝ e (s x • e) = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]

theorem layerLift_fderiv (he : ‖e‖ = 1) (hd : DifferentiableAt ℝ (layerLift e s) x) :
    (innerSL ℝ e).comp (fderiv ℝ (layerLift e s) x) = fderiv ℝ s x := by
  have h := ((innerSL ℝ e).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [layerLift_proj he s] at h
  exact h.symm

end Crossing.Contact
end
