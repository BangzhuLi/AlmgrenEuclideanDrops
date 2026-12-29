module

public import Frontier.GradientSequence
public import Frontier.Model

@[expose] public section

/-! Dominated directional tests. No integrability bound uniform over the
transport scales is needed when removing either mollification. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

theorem directional_test_limit (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v w : Model.X n) (hm : ∀ j, Measurable (Y j)) (hb : ∀ j y, ‖Y j y‖ ≤ M)
    (ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => Y j y) atTop (𝓝 (T y))) :
    IntegrableOn (fun y => fderiv ℝ f y v * inner ℝ (T y) w) E ∧
    Tendsto (fun j => ∫ y in E, fderiv ℝ f y v * inner ℝ (Y j y) w) atTop
      (𝓝 (∫ y in E, fderiv ℝ f y v * inner ℝ (T y) w)) := by
  let g := fun y => fderiv ℝ f y v
  have hg : Continuous g := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun y => ‖g y‖ * (M * ‖w‖)) (volume.restrict E) :=
    ((hg.integrable_of_hasCompactSupport (μ := volume) (hc.fderiv_apply ℝ v)).norm.mul_const
      (M * ‖w‖)).integrableOn
  have hmeas j : AEStronglyMeasurable (fun y => g y * inner ℝ (Y j y) w) (volume.restrict E) :=
    (hg.measurable.mul (((continuous_id (X := Model.X n)).inner (continuous_const (y := w))).measurable.comp (hm j))).aestronglyMeasurable
  have hbound j y : ‖g y * inner ℝ (Y j y) w‖ ≤ ‖g y‖ * (M * ‖w‖) := by
    rw [norm_mul, Real.norm_eq_abs (inner ℝ _ _)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb j y) (norm_nonneg w))) (norm_nonneg _)
  have hlim : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => g y * inner ℝ (Y j y) w) atTop
      (𝓝 (g y * inner ℝ (T y) w)) :=
    ht.mono fun y hy => tendsto_const_nhds.mul (hy.inner tendsto_const_nhds)
  exact ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim)
    (hlim.mono fun y hy => le_of_tendsto hy.norm (Eventually.of_forall fun j => hbound j y)),
    tendsto_integral_of_dominated_convergence _ hmeas hi
      (fun j => Eventually.of_forall (hbound j)) hlim⟩

theorem lip_bound_at_zero (ht : LipschitzWith B T) {x : Model.X n} (hx : ‖x‖ ≤ M) :
    ‖T x‖ ≤ (B : ℝ) * M + ‖T 0‖ := by
  have h := ht.dist_le_mul x 0
  rw [dist_zero_right] at h
  exact (norm_le_insert' (T x) (T 0)).trans (by
    rw [← dist_eq_norm, add_comm]
    exact add_le_add_left (h.trans (mul_le_mul_of_nonneg_left hx B.2)) _)

end Crossing.Contact
end
