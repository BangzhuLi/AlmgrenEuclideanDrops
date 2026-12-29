module

public import Frontier.SmoothTarget
public import Frontier.InverseTrace
public import Frontier.ApproxDefect

@[expose] public section

/-! Removing the outer smoothing at fixed transport scale.
The dominating bound can depend on the Lipschitz constant C of ψ.
No assertion about the singular part of the Hessian is used. -/
open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v : Model.X n}

private theorem norm_le_of_abs_inner_on_ball {x : Model.X n} {b : ℝ}
    (h : ∀ w, ‖w‖ ≤ 1 → |inner ℝ x w| ≤ b) : ‖x‖ ≤ b := by
  by_cases hx : x = 0
  · simpa [hx] using h 0 (by simp)
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hw : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  have ht := h _ hw
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul, abs_of_pos hp] at ht
  exact ht

/-- At any fixed transport scale the action of the absolutely continuous
Hessian on every unit-ball vector is integrable on the entire target. -/
theorem TransportDefect.target_action_integrable
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R) (hv : ‖v‖ ≤ 1) :
    IntegrableOn (fun y => U y v) E volume := by
  have hm : Measurable (fun y => U y v) :=
    (continuous_id.clm_apply (continuous_const (y := v))).measurable.comp ht.inverse_hessian.1
  refine (hd.inverse_integrable.const_mul (W (C : ℝ) ^ 3)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae ht.inverse_hessian.2] with y hy
  have hs : (U y).toLinearMap.IsSymmetric := hy.2.2.2.1
  have hu : ∀ z, 0 ≤ inner ℝ (U y z) z := by
    intro z
    rw [real_inner_comm]
    exact hy.2.2.1 z
  refine norm_le_of_abs_inner_on_ball (fun w hw => ?_)
  have h := abs_inner_comp_le_trace hs hu
    (show ‖ContinuousLinearMap.id ℝ (Model.X n)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) hv hw
  rw [one_mul] at h
  exact h.trans (trace_le_W_cube_inverseCost hs hu (gradient_norm_le_lip ht.backward.2 y))

/-- Convergence of weighted derivative integrals after the inner
limit, for any uniformly bounded measurable test weights with an a.e. limit. -/
theorem LipSmoothing.outer_integral_limit (hY : LipSmoothing T B Y)
    (hT : LipschitzWith B T)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R) (hv : ‖v‖ ≤ 1)
    {a : ℕ → Model.X n → ℝ} {b : Model.X n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ j, AEStronglyMeasurable (a j) (volume.restrict E))
    (hb : ∀ j, ∀ᵐ y ∂volume.restrict E, |a j y| ≤ M)
    (ha : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => a j y) atTop (𝓝 (b y))) :
    IntegrableOn (fun y => b y • (fderiv ℝ T (gradient ψ y) (U y v))) E volume ∧
    Tendsto (fun j => ∫ y in E, a j y • (fderiv ℝ (Y j) (gradient ψ y) (U y v))) atTop
      (𝓝 (∫ y in E, b y • (fderiv ℝ T (gradient ψ y) (U y v)))) := by
  let F := fun j y => a j y • (fderiv ℝ (Y j) (gradient ψ y) (U y v))
  let G := fun y => b y • (fderiv ℝ T (gradient ψ y) (U y v))
  let H₀ := fun y => (M * (B : ℝ)) * ‖U y v‖
  have hi : Integrable H₀ (volume.restrict E) :=
    (hd.target_action_integrable ht hv).norm.const_mul _
  have hc : Continuous (fun t : (Model.X n →L[ℝ] Model.X n) ×
      (Model.X n →L[ℝ] Model.X n) => t.1 (t.2 v)) :=
    continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)
  have hmeas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict E) := by
    have hdj := ((hY.C1 j).continuous_fderiv one_ne_zero).measurable.comp
      (gradient_measurable ψ)
    exact (hm j).smul (hc.measurable.comp (hdj.prodMk ht.inverse_hessian.1)).aestronglyMeasurable
  have hdom (j : ℕ) : ∀ᵐ y ∂volume.restrict E, ‖F j y‖ ≤ H₀ y := by
    filter_upwards [hb j] with y hy
    unfold F H₀
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul hy (((fderiv ℝ (Y j) (gradient ψ y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hY.deriv_bound _ _) (norm_nonneg _))) (norm_nonneg _)
      hM
  have hlim : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => F j y) atTop (𝓝 (G y)) := by
    filter_upwards [ha, differentiable_at_backward_ae ht hT] with y hy hy'
    exact hy.smul ((hc.tendsto (fderiv ℝ T (gradient ψ y), U y)).comp
      ((hY.deriv _ hy').prodMk_nhds tendsto_const_nhds))
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) ?_,
    tendsto_integral_of_dominated_convergence H₀ hmeas hi hdom hlim⟩
  filter_upwards [hlim, ae_all_iff.mpr hdom] with y hy hb'
  exact le_of_tendsto hy.norm (Eventually.of_forall hb')

end Crossing.Contact
end
