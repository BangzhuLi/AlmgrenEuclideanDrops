module

public import Frontier.Normal
public import Frontier.ForwardTest

@[expose] public section

/-! Pointwise inverse perimeter test before cut-off or integration. -/
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]

/-- Apply this at q = ∇ψδ. Regularity and convexity of ψδ belong to the
mollification step. No strict positivity of the test Hessian is necessary. -/
theorem inverse_test {q : X → X} {Q : X →L[ℝ] X} {y : X}
    (hd : HasFDerivAt q Q y) (hs : Q.toLinearMap.IsSymmetric)
    (hq : ∀ v, 0 ≤ inner ℝ (Q v) v) :
    let Z := (gradient (W (X := X))) ∘ q
    ‖Z y‖ < 1 ∧ HasFDerivAt Z (((W (q y))⁻¹ • bend (q y)).comp Q) y ∧
    0 ≤ LinearMap.trace ℝ X (fderiv ℝ Z y).toLinearMap := by
  have hw : gradient (W (X := X)) = normal := funext fun z => (W_gradient z).gradient
  rw [hw]
  have hz := (normal_deriv (q y)).comp y hd
  refine ⟨norm_normal_lt_one _, hz, ?_⟩
  rw [hz.fderiv]
  refine MetricOT.trace_test_nonneg
    (((W (q y))⁻¹ • bend (q y)).toLinearMap) Q.toLinearMap ?_ hs hq
  intro v
  change 0 ≤ inner ℝ ((W (q y))⁻¹ • bend (q y) v) v
  rw [real_inner_smul_left]
  exact mul_nonneg (inv_pos.mpr (W_pos _)).le (bend_nonneg _ _)

end Crossing.Jacobian

