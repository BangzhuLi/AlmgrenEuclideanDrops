module

public import Frontier.InverseFatou

@[expose] public section

/-! The variation deficit controls weak derivative defects. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

private theorem signed_test_tendsto {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : X → X →L[ℝ] X} {p : ℕ → X} {U : ℕ → X →L[ℝ] X} {x : X} {D : X →L[ℝ] X}
    (hT : Continuous T) (hp : Tendsto p atTop (𝓝 x)) (hU : Tendsto U atTop (𝓝 D))
    (b : ℝ) (v w : X) :
    Tendsto (fun j => b * inner ℝ (T (p j) (U j v)) w) atTop (𝓝 (b * inner ℝ (T x (D v)) w)) := by
  have hct : Continuous (fun t : X × (X →L[ℝ] X) => b * inner ℝ (T t.1 (t.2 v)) w) :=
    continuous_const.mul (((hT.comp continuous_fst).clm_apply
      (continuous_snd.clm_apply continuous_const)).inner continuous_const)
  exact (hct.tendsto _).comp (hp.prodMk_nhds hU)

/-- The possible loss in integration by parts is controlled without postulating
any chain rule for the singular part of a Hessian. -/
theorem localized_signed_defect (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {L : ℝ≥0} {u : ℕ → Model.X n → ℝ} (hs : GradientSequence g L u)
    {U : Model.X n → Model.X n →L[ℝ] Model.X n} (hu : ∀ᵐ z ∂volume, HessianAt g (U z) z)
    {φ : Model.X n → ℝ} {T : Model.X n → Model.X n →L[ℝ] Model.X n}
    {v w : Model.X n} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hφ : ∀ x, |φ x| ≤ C)
    (hb : ∀ j x, φ x ≠ 0 → ‖gradient (u j) x‖ ≤ B)
    (hT : Continuous T) (hm : ∀ z, ‖T z‖ ≤ M)
    (hmeas : ∀ j, IntegrableOn (fun z => φ z *
      inner ℝ (T (gradient (u j) z) (fderiv ℝ (gradient (u j)) z v)) w) E volume)
    (ha : Tendsto (fun j => ∫ z in E, φ z *
      inner ℝ (T (gradient (u j) z) (fderiv ℝ (gradient (u j)) z v)) w) atTop (𝓝 a)) :
    IntegrableOn (fun z => φ z * inner ℝ (T (gradient g z) (U z v)) w) E volume ∧
    |a - (∫ z in E, φ z * inner ℝ (T (gradient g z) (U z v)) w)| ≤
      C * M * W B ^ 3 * inverseLoss E g U := by
  have hp := W_pos B
  refine signed_defect_of_inverse he hf hs hu (C := C*M*W B^3) (by positivity) hmeas ?_ ha ?_
  · intro j z
    have h := smooth_gradient_psd (hs.1 j).1 (hs.1 j).2.1 z
    exact local_derivative_control hC hM (hφ z) (hb j z) h.1
      (fun t => by rw [real_inner_comm]; exact h.2 t) (hm _) hv hw
  filter_upwards [ae_restrict_of_ae hu] with z h
  have hz := hs.2 z (U z) h
  exact signed_test_tendsto hT hz.1 hz.2 (φ z) v w


end Crossing.Contact
end
