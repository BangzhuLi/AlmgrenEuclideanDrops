module

public import Frontier.LayerAverage

@[expose] public section

/-! Value and directional derivative estimates at every slope. The exceptional
set for the original derivative does not depend on the kernel or its scale. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {q p x y z v e : Model.X n}
  {A C r : ℝ} {s k : Model.X n → ℝ} {L : ℝ≥0}


def layerMoll (e : Model.X n) (k s : Model.X n → ℝ) (r : ℝ) : Model.X n → ℝ :=
  (innerSL ℝ e) ∘ moll volume k (layerLift e s) r

theorem layerMoll_value (he : ‖e‖ = 1) (hL : LipschitzWith L s)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A)
    (hb : ∀ q, |s q| ≤ A * reciprocalW q ^ 2) (x : Model.X n) :
    |layerMoll e k s r x| ≤ 4*A*(1 - ‖normal x‖^2) := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hF := layerLift_lip he hL
  have hi : Integrable (fun z => k z • layerLift e s (x - r • z)) volume :=
    (hk.smul (hF.continuous.comp (continuous_const.sub
      (continuous_id.const_smul r)))).integrable_of_hasCompactSupport hc.smul_right
  apply layer_average_le (F := layerLift e s) (innerSL ℝ e) hk hs hp hm hr hr' x hi
  refine Eventually.of_forall fun q hq => ?_
  change |((innerSL ℝ e) ∘ (layerLift e s)) q| ≤ _
  rw [layerLift_proj he s,← eq_sub_of_add_eq (reciprocalW_sq x)]
  have hh := pow_le_pow_left₀ (reciprocalW_pos q).le (reciprocalW_local hq) 2
  refine (hb q).trans ((mul_le_mul_of_nonneg_left hh hA).trans_eq ?_)
  ring

theorem layerMoll_deriv (he : ‖e‖ = 1) (hL : LipschitzWith L s)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ A*(reciprocalW q)^2*
        Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) (x v : Model.X n) :
    |fderiv ℝ (layerMoll e k s r) x v| ≤
      16*A*(reciprocalW x)^2*Real.sqrt (‖v‖^2 - inner ℝ (normal x) v ^2) := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hF := layerLift_lip he hL
  obtain ⟨hi,hd⟩ := moll_hasFDerivAt_integral (μ := volume) hF hk hc hr.ne' x
  let T : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ :=
    (innerSL ℝ e).comp (ContinuousLinearMap.apply ℝ (Model.X n) v)
  rw [layerMoll,((innerSL ℝ e).hasFDerivAt.comp x hd).fderiv]
  apply layer_average_le (F := fderiv ℝ (layerLift e s)) T hk hs hp hm hr hr' x hi
  have ha : ∀ᵐ q ∂volume, DifferentiableAt ℝ (layerLift e s) q := hF.ae_differentiableAt
  filter_upwards [ha,hD] with q hq hDq
  intro hx
  change |((innerSL ℝ e).comp (fderiv ℝ (layerLift e s) q)) v| ≤ _
  rw [layerLift_fderiv he hq]
  have hdv := hDq v
  rw [mul_assoc] at hdv
  refine hdv.trans ((mul_le_mul_of_nonneg_left (layerWeight_local hx v) hA).trans_eq ?_)
  unfold layerWeight
  ring

end Crossing.Contact
end
