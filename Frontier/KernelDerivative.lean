module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open ContinuousLinearMap Function MeasureTheory Metric Filter Set
open scoped NNReal Topology Convolution
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- Differentiate a translated compact kernel against a continuous field. -/
theorem kernel_deriv {F : X → X} {p : X → ℝ} (hc : Continuous F) (hp : ContDiff ℝ 2 p)
    (hs : Function.support p ⊆ Metric.ball 0 1) :
    HasFDerivAt (fun y : X => ∫ z, p (y-z) • F z ∂μ)
      (∫ z, (fderiv ℝ p (-z)).smulRight (F z) ∂μ) 0 := by
  have hcp : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans Metric.ball_subset_closedBall)
  have h := hcp.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E := X)).flip
    (hc.locallyIntegrable (μ := μ)) (hp.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) (0 : X)
  simp only [MeasureTheory.convolution, zero_sub] at h
  exact h

end Crossing.Contact
end
