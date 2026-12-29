module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A lower bound in the metric given by G, without simultaneously
diagonalizing two endomorphisms. No invertibility of B is needed. -/
noncomputable section
namespace LiMath.Geometry.StressMetric
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {B T G L S R : Module.End ℝ X} {b s : ℝ}

/-- Lower bound for L in the bilinear form induced by G. -/
def Lower (G L : Module.End ℝ X) (b : ℝ) : Prop :=
  ∀ x, b * inner ℝ (G x) x ≤ inner ℝ (L x) (G x)

/-- The two geometric differential identities imply the metric bound.
The key cancellation has nonnegative remainder
b times the sum of the quadratic forms of T at x and of B at T x,
divided by s. -/
theorem geometric_lower (hs : 0 < s) (hb : 0 ≤ b) (hB : B.IsSymmetric)
    (hBp : ∀ x, 0 ≤ inner ℝ (B x) x)
    (hTp : ∀ x, 0 ≤ inner ℝ (T x) x)
    (hG : s • (B * G) = 1 + B * T)
    (hL : L = (b * s) • (B * G)) : Lower G L b := by
  intro x
  have e : s • B (G x) = x + B (T x) := DFunLike.congr_fun hG x
  have h : 0 ≤ inner ℝ (B (T x)) (G x) := by
    rw [hB (T x) (G x)]
    apply nonneg_of_mul_nonneg_left _ hs
    rw [mul_comm, ← real_inner_smul_right, e, inner_add_right, real_inner_comm (B (T x)) (T x)]
    exact add_nonneg (hTp x) (hBp (T x))
  have el : L x = b • (x + B (T x)) := by
    rw [hL, ← e, ← mul_smul]
    rfl
  rw [el, real_inner_smul_left, inner_add_left, real_inner_comm (G x) x]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h) hb

/-- Transfer a metric bound to the usual order on quadratic forms by
a symmetric square root S and its right inverse R. -/
theorem conjugate_lower (h : Lower G L b) (hS : S.IsSymmetric)
    (hG : S * S = G) (hSR : S * R = 1) (v : X) :
    b * ‖v‖ ^ 2 ≤ inner ℝ ((S * L * R) v) v := by
  have e : S (R v) = v := DFunLike.congr_fun hSR v
  have eg : G (R v) = S v := by rw [← hG, Module.End.mul_apply, e]
  have hv := h (R v)
  rw [eg, hS v (R v), e, real_inner_self_eq_norm_sq] at hv
  rw [Module.End.mul_apply, Module.End.mul_apply, hS]
  exact hv

/-- Positivity of the shifted stress after the same change of metric. -/
theorem shifted_stress (h : Lower G L b) (hS : S.IsSymmetric)
    (hG : S * S = G) (hSR : S * R = 1)
    {c : ℝ} (hc : 0 ≤ b + c) (v : X) :
    0 ≤ inner ℝ ((S * (L + c • (1 : Module.End ℝ X)) * R) v) v := by
  have t := conjugate_lower h hS hG hSR v
  have e : S (R v) = v := DFunLike.congr_fun hSR v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul, e, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at t ⊢
  linarith only [t, mul_nonneg hc (sq_nonneg ‖v‖)]

/-- The conjugate of a product B G is symmetric even when B and G
do not commute. -/
theorem conjugate_symmetric (hS : S.IsSymmetric) (hG : S * S = G)
    (hSR : S * R = 1) (hB : B.IsSymmetric) :
    (S * (B * G) * R).IsSymmetric := by
  rw [← hG, mul_assoc S (B * (S * S)), mul_assoc B, mul_assoc S S,
    hSR, mul_one]
  intro x y
  simp only [Module.End.mul_apply]
  rw [hS, hB, hS]

end LiMath.Geometry.StressMetric
