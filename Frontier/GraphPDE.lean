module

public import Frontier.GraphJet

@[expose] public section

/-! Elliptic equations on a curl-free field with variable coefficients. -/
open Set Metric MeasureTheory LiMath.Analysis Filter
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
  {D : Set X} {y x e : X} {M t : ℝ} {V : X → X} {f : X → ℝ}
  {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {R : X →L[ℝ] X}

structure GraphFrameAt (A : (X →L[ℝ] X) →L[ℝ] ℝ) (R : X →L[ℝ] X) : Prop where
  symm : R.toLinearMap.IsSymmetric
  det : R.det ≠ 0
  bound : ‖R‖ ≤ 1
  elliptic : ∀ a, ‖a‖ ≤ 2 * ‖R a‖
  tr : ∀ B, LinearMap.trace ℝ X ((R.comp R).comp B).toLinearMap = A B

structure GraphPDE (A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)) (V : X → X)
    (f : X → ℝ) (D : Set X) : Prop where
  symm : ∀ z ∈ D, (fderiv ℝ V z).toLinearMap.IsSymmetric
  equation : ∀ z ∈ D, A z (fderiv ℝ V z) = f z
  frames : ∀ z ∈ D, ∃ R, GraphFrameAt (A z) R

end Crossing.Contact
end
