module

public import Frontier.ForwardTrace
public import Frontier.Hessian

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
open OAI.WeakMTWTransport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K E : Set X} {F f g φ Φ ψ : X → ℝ} {p Z : X → X} {L C R : ℝ≥0} {s : ℝ}
  {H U : X → X →L[ℝ] X}

/-- Bound including nondifferentiability points, where the default gradient
is zero. The original Lipschitz constant is preserved. -/
theorem gradient_norm_le_lip (hf : LipschitzWith L f) (x : X) : ‖gradient f x‖ ≤ L := by
  change ‖(InnerProductSpace.toDual ℝ X).symm (fderiv ℝ f x)‖ ≤ L
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hf

theorem smooth_gradient_C1 (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  let T := (InnerProductSpace.toDual ℝ X).symm
  exact T.toContinuousLinearEquiv.contDiff.comp hd

theorem smooth_gradient_support (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ univ f) (x y : X) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y :=
  ConvexProximal.gradient_subgradient hc (hf.differentiable (by decide) x).hasFDerivAt y
    (mem_univ y)

/-- Symmetry and nonnegative quadratic form of the Hessian at every point. -/
theorem smooth_gradient_psd (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ univ f) (x : X) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric ∧
    ∀ v, 0 ≤ inner ℝ v (fderiv ℝ (gradient f) x v) := by
  have hd := ((smooth_gradient_C1 hf).differentiable one_ne_zero x).hasFDerivAt
  have hs : ∀ y ∈ (univ : Set X), ∀ z ∈ (univ : Set X),
      f y + inner ℝ (gradient f y) (z - y) ≤ f z :=
    fun y _ z _ => smooth_gradient_support hf hc y z
  constructor
  · exact symmetric_support_derivative convex_univ (by simp)
      (fun y _ => (hf.differentiable (by decide) y).hasFDerivAt.hasGradientAt)
      (mem_univ x) hd.hasFDerivWithinAt
  · intro v
    rw [real_inner_comm]
    exact slope_deriv_nonneg hs (by simp) hd.hasFDerivWithinAt v

end Crossing.Contact
end
