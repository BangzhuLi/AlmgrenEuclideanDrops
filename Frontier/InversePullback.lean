module

public import Frontier.LipschitzInverse
public import Frontier.MovingInverse

@[expose] public section

/-! Passing from the inverse transport defect to a bound for the derivative
of the displacement on the target. -/
open Set
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {S E : Set X} {p T q : X → X} {x y : X}
    {G U : X →L[ℝ] X} {H : Module.End ℝ X} {b J : ℝ} {B L : ℝ≥0}

/-- Only the relative derivative of the target map is required.
The constant in the estimate is the *source* inverse Lipschitz bound. -/
theorem InverseExcess.displacement_derivative
    (he : InverseExcess G.toLinearMap H U.toLinearMap b J)
    (hsp : SpectralPair G.toLinearMap H U.toLinearMap) (hb : 0 < b)
    (ha : AntilipschitzWith L (fun x : S => p x))
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p S)
    (hx : x ∈ interior S) (hp : HasFDerivWithinAt p G S x)
    (hy : q y = p x) (hq : HasFDerivWithinAt q U E y) :
    ∃ D : X →L[ℝ] X, HasFDerivWithinAt (fun z => T (q z) - z) D E y ∧
      ∀ v, ‖D v‖ ≤
        4 * Real.sqrt ((L : ℝ) * (J / b) * inner ℝ (U v) v) +
          2 * Real.sqrt (J / b) * ‖v‖ := by
  obtain ⟨hD,hDG,_,hbound⟩ := inverse_derivative_on_image ha hT hinv hx hp
  have hder : HasFDerivAt T (fderiv ℝ T (p x)) (q y) := by
    rw [hy]
    exact hD.hasFDerivAt
  refine ⟨(fderiv ℝ T (p x)).comp U - ContinuousLinearMap.id ℝ X,
    (hder.comp_hasFDerivWithinAt y hq).sub (hasFDerivWithinAt_id (𝕜 := ℝ) y E), ?_⟩
  exact he.moving_metric_bound hsp hb hDG hbound

end Crossing.Contact
end
