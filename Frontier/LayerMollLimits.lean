module

public import Frontier.LayerMollBounds

@[expose] public section

/-! The scalar regularizations converge in value everywhere and in derivative
at every differentiability point of the lifted Lipschitz field. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {q p x y z v e : Model.X n}
  {A C r : ℝ} {s k : Model.X n → ℝ} {L : ℝ≥0}


theorem layerMoll_smooth (he : ‖e‖ = 1) (hL : LipschitzWith L s)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : 0 < r) : ContDiff ℝ 1 (layerMoll e k s r) :=
  (innerSL ℝ e).contDiff.comp (((moll_smooth (layerLift_lip he hL) hk hs hp hm hr).1).of_le
    (by norm_num))

theorem layerMoll_limit (he : ‖e‖ = 1) (hL : LipschitzWith L s)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    {t : ℕ → ℝ} (hr : ∀ j, 0 < t j) (ht : Tendsto t atTop (𝓝 0)) (x : Model.X n) :
    Tendsto (fun j => layerMoll e k s (t j) x) atTop (𝓝 (s x)) := by
  have hF := layerLift_lip he hL
  have hv : Tendsto (fun j => moll volume k (layerLift e s) (t j) x)
      atTop (𝓝 (layerLift e s x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => (moll_smooth hF hk hs hp hm (hr j)).2.2 x)
      (by simpa only [mul_zero] using ht.const_mul (L : ℝ))
  have h := ((innerSL ℝ e).continuous.tendsto _).comp hv
  rw [show (innerSL ℝ e) (layerLift e s x) = s x from congrFun (layerLift_proj he s) x] at h
  exact h

theorem layerMoll_limit_deriv (he : ‖e‖ = 1) (hL : LipschitzWith L s)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    {t : ℕ → ℝ} (hr : ∀ j, 0 < t j) (ht : Tendsto t atTop (𝓝 0))
    (hd : DifferentiableAt ℝ (layerLift e s) x) :
    Tendsto (fun j => fderiv ℝ (layerMoll e k s (t j)) x) atTop (𝓝 (fderiv ℝ s x)) := by
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hr⟩
  have hF := layerLift_lip he hL
  have hf := (moll_fderiv_tendsto hF hd hk hs hp hm).comp ht'
  have hc : Continuous (fun D : Model.X n →L[ℝ] Model.X n => (innerSL ℝ e).comp D) :=
    continuous_const.clm_comp continuous_id
  have hh := (hc.tendsto (fderiv ℝ (layerLift e s) x)).comp hf
  rw [layerLift_fderiv he hd] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  have hsm := (moll_smooth hF hk hs hp hm (hr j)).1
  exact ((innerSL ℝ e).hasFDerivAt.comp x
    (hsm.differentiable (by norm_num) x).hasFDerivAt).fderiv.symm

end Crossing.Contact
end
