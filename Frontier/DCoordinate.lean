module

public import Frontier.SlopeData
public import Frontier.Symmetry
public import Frontier.Coordinates
public import LiMath.Geometry.StressMetric

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {s : X → ℝ} {p u : X → X} {x : X}

/-- Differentiate s p = id + u at interior points. -/
theorem derivative_slope (hsp : ∀ᶠ y in 𝓝 x, s y • p y = y + u y)
    (hs : HasGradientAt (fun y => -s y) (p x) x)
    (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x) (v : X) :
    s x • (fderiv ℝ p x v) = (v + inner ℝ (p x) v • p x) + fderiv ℝ u x v := by
  have ds : HasFDerivAt s (-(InnerProductSpace.toDual ℝ X (p x))) x := by
    change HasGradientAt (-s) (p x) x at hs
    simpa only [neg_neg] using hs.hasFDerivAt.neg
  have h := (ds.smul hp.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun y => y + u y) (hsp.mono fun _ e => e.symm)
  have e := DFunLike.congr_fun (h.unique ((hasFDerivAt_id x).add hu.hasFDerivAt)) v
  change s x • (fderiv ℝ p x v) + (-inner ℝ (p x) v) • p x = v + fderiv ℝ u x v at e
  rw [neg_smul, ← sub_eq_add_neg] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

end Crossing.Jacobian

