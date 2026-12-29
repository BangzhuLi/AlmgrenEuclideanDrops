module

public import Frontier.Pointwise
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! The sign used before applying Fatou to the forward approximations.
The test Hessian can be singular and has no determinant constraint. -/
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]

theorem trace_test_nonneg (A Q : Module.End ℝ X)
    (ha : ∀ v, 0 ≤ inner ℝ (A v) v) (hs : Q.IsSymmetric)
    (hq : ∀ v, 0 ≤ inner ℝ (Q v) v) :
    0 ≤ LinearMap.trace ℝ X (A * Q) := by
  classical
  let e : OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X := hs.eigenvectorBasis rfl
  let w := hs.eigenvalues rfl
  have he (i) : Q (e i) = w i • e i := hs.apply_eigenvectorBasis rfl i
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    e.coe_toBasis, e.coe_toBasis_repr_apply, e.repr_apply_apply]
  apply Finset.sum_nonneg
  intro i _
  have hw := hq (e i)
  rw [he i, real_inner_smul_left, e.inner_eq_one, mul_one] at hw
  rw [Module.End.mul_apply, he i, map_smul, real_inner_smul_right, real_inner_comm]
  exact mul_nonneg hw (ha _)

/-- R22 forward test with an arbitrary symmetric semidefinite Hessian Q.
Only the upper trace estimate remains an input from the contact argument. -/
theorem Pointwise.forward_nonneg {G H U L D Q : Module.End ℝ X} {b f a : ℝ}
    (h : Pointwise G H U L D b) (ht : LinearMap.trace ℝ X L - b ≤ f + a)
    (hQ : Q.IsSymmetric) (hp : ∀ x, 0 ≤ inner ℝ x (Q x)) :
    0 ≤ LinearMap.trace ℝ X ((L + (f - LinearMap.trace ℝ X L + a) •
      (1 : Module.End ℝ X)) * (Q * G)) := by
  obtain ⟨_, _, _, S, R, _, hs, _, hg, hsr, hrs, _, _, _, _, _, _, _, _, ha⟩ := h
  obtain ⟨_, hsym, hnn⟩ := conjugate_forward hs hsr hg hQ hp
  rw [← trace_change hrs, conjugate_mul hrs]
  exact trace_test_nonneg _ _ (ha f a ht).1 hsym hnn

end Crossing.MetricOT

