module

public import Frontier.SmoothInverse
public import Frontier.GradientSequence
public import Frontier.DoubleTransport

@[expose] public section

/-! Approximation on the transport target.  Differentiability of the outer
map along the backward gradients follows by absolute continuity of their
distribution.  Relative derivatives are unique on the dense set where the
backward potential is differentiable. -/
open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K E : Set X} {p T : X → X} {φ Φ ψ : X → ℝ}
    {H U : X → X →L[ℝ] X} {B C R : ℝ≥0} {Y : ℕ → X → X}
    {u : ℕ → X → ℝ} {y : X} {D A : X →L[ℝ] X}

section
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem differentiable_at_backward_ae
    (ht : TransportConclusion μ K E p φ Φ ψ H U C R) (hT : LipschitzWith B T) :
    ∀ᵐ y ∂μ.restrict E, DifferentiableAt ℝ T (gradient ψ y) := by
  apply ae_of_ae_map (gradient_measurable ψ).aemeasurable
  rw [ht.backward_push]
  exact (hT.ae_differentiableAt (μ := μ)).filter_mono ht.source.ae_le

end

/-- Uniqueness at every point, not just Lebesgue-a.e. -/
theorem unique_diff_lip_domain (hψ : LipschitzWith C ψ) (y : X) :
    UniqueDiffWithinAt ℝ {z | DifferentiableAt ℝ ψ z} y := by
  borelize X
  have hd := Measure.dense_of_ae (hψ.ae_differentiableAt (μ := Measure.addHaar))
  apply UniqueDiffWithinAt.mono_closure uniqueDiffWithinAt_univ
  exact fun z _ => hd z

theorem target_displacement_deriv_eq
    (hψ : LipschitzWith C ψ) (hU : HessianAt ψ A y)
    (hT : DifferentiableAt ℝ T (gradient ψ y))
    (hd : HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
      {z | DifferentiableAt ℝ ψ z} y) :
    D = (fderiv ℝ T (gradient ψ y)).comp A - ContinuousLinearMap.id ℝ X :=
  (unique_diff_lip_domain hψ y).eq hd
    ((hT.hasFDerivAt.comp_hasFDerivWithinAt y hU.2.1).sub
      (hasFDerivWithinAt_id (𝕜 := ℝ) y _))

omit [FiniteDimensional ℝ X] in
private theorem tendsto_comp_sub_id {V W : ℕ → X →L[ℝ] X}
    (hV : Tendsto V atTop (𝓝 D)) (hW : Tendsto W atTop (𝓝 A)) :
    Tendsto (fun j => (V j).comp (W j) - ContinuousLinearMap.id ℝ X)
      atTop (𝓝 (D.comp A - ContinuousLinearMap.id ℝ X)) := by
  have hc : Continuous (fun z : (X →L[ℝ] X) × (X →L[ℝ] X) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  exact ((hc.tendsto (D,A)).comp (hV.prodMk_nhds hW)).sub tendsto_const_nhds

/-- The displacement derivative obtained existentially on the target is
the actual limit of the derivatives with only the outer map smoothed. -/
theorem LipSmoothing.target_derivative (hY : LipSmoothing T B Y)
    (hψ : LipschitzWith C ψ) (hU : HessianAt ψ A y)
    (hT : DifferentiableAt ℝ T (gradient ψ y))
    (hd : HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
      {z | DifferentiableAt ℝ ψ z} y) :
    Tendsto (fun j => (fderiv ℝ (Y j) (gradient ψ y)).comp A - ContinuousLinearMap.id ℝ X)
      atTop (𝓝 D) := by
  rw [target_displacement_deriv_eq hψ hU hT hd]
  exact tendsto_comp_sub_id (hY.deriv _ hT) tendsto_const_nhds

/-- Genuine C¹ displacement test candidates, with both maps smoothed. -/
theorem LipSmoothing.smooth_displacement (hY : LipSmoothing T B Y)
    (hu : GradientSequence ψ C u) (j k : ℕ) :
    ContDiff ℝ 1 (fun z => Y j (gradient (u k) z) - z) :=
  ((hY.C1 j).comp (smooth_gradient_C1 (hu.1 k).1)).sub contDiff_id

theorem LipSmoothing.smooth_displacement_fderiv (hY : LipSmoothing T B Y)
    (hu : GradientSequence ψ C u) (j k : ℕ) (y : X) :
    fderiv ℝ (fun z => Y j (gradient (u k) z) - z) y =
      (fderiv ℝ (Y j) (gradient (u k) y)).comp (fderiv ℝ (gradient (u k)) y) -
        ContinuousLinearMap.id ℝ X := by
  have h := ((smooth_gradient_C1 (hu.1 k).1).differentiable one_ne_zero y).hasFDerivAt
  have h' := ((hY.C1 j).differentiable one_ne_zero (gradient (u k) y)).hasFDerivAt
  exact ((h'.comp y h).sub (hasFDerivAt_id (𝕜 := ℝ) y)).fderiv

/-- For fixed outer smoothing, first remove the smoothing of the potential.
The order of limits avoids differentiating a Lipschitz map at moving points. -/
theorem LipSmoothing.inner_limit (hY : LipSmoothing T B Y)
    (hu : GradientSequence ψ C u) (hU : HessianAt ψ A y) (j : ℕ) :
    Tendsto (fun k => Y j (gradient (u k) y) - y) atTop (𝓝 (Y j (gradient ψ y) - y)) ∧
    Tendsto (fun k => fderiv ℝ (fun z => Y j (gradient (u k) z) - z) y) atTop
      (𝓝 ((fderiv ℝ (Y j) (gradient ψ y)).comp A - ContinuousLinearMap.id ℝ X)) := by
  obtain ⟨hv,hd⟩ := hu.2 y A hU
  have hlim := (((hY.C1 j).continuous_fderiv one_ne_zero).tendsto _).comp hv
  refine ⟨(((hY.C1 j).continuous.tendsto _).comp hv).sub tendsto_const_nhds, ?_⟩
  simp only [hY.smooth_displacement_fderiv hu]
  exact tendsto_comp_sub_id hlim hd

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- At target-a.e. points this one sequence works for any given relative
derivative of the original displacement, including a derivative supplied
by a weighted excess bound. -/
theorem LipSmoothing.target_ae (hY : LipSmoothing T B Y)
    (ht : TransportConclusion μ K E p φ Φ ψ H U C R) (hT : LipschitzWith B T) :
    ∀ᵐ y ∂μ.restrict E,
      DifferentiableAt ℝ T (gradient ψ y) ∧
      Tendsto (fun j => fderiv ℝ (Y j) (gradient ψ y)) atTop
        (𝓝 (fderiv ℝ T (gradient ψ y))) ∧
      Tendsto (fun j => Y j (gradient ψ y) - y) atTop (𝓝 (T (gradient ψ y) - y)) ∧
      ∀ D : X →L[ℝ] X, HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
        {z | DifferentiableAt ℝ ψ z} y →
        Tendsto (fun j => (fderiv ℝ (Y j) (gradient ψ y)).comp (U y) -
          ContinuousLinearMap.id ℝ X) atTop (𝓝 D) := by
  filter_upwards [differentiable_at_backward_ae ht hT, ae_restrict_of_ae ht.inverse_hessian.2]
    with y h hU
  exact ⟨h, hY.deriv _ h, (hY.pointwise _).sub tendsto_const_nhds,
    fun _ hd => hY.target_derivative ht.backward.2 hU h hd⟩

end Crossing.Contact
end
