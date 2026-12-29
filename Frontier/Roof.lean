module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The support estimate for the regularized enclosing-sphere coordinates. -/
open Set

namespace Crossing.Jacobian

/-- In §4, u is the supporting slope of F, δ regularizes the square root
and ε is a uniform lower bound for 1/s. The proof uses the support plane
of F, without assuming that -s is strongly convex. -/
theorem roof_support {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {ε : ℝ} {F s : X → ℝ} {u p : X → X} {δ : ℝ}
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hsq : ∀ x ∈ K, (s x)^2 = -2 * F x - ‖x‖^2 + δ^2)
    (hs : ∀ x ∈ K, 0 < s x) (hb : ∀ x ∈ K, ε * s x ≤ 1)
    (hp : ∀ x ∈ K, s x • p x = x + u x) :
    ∀ x ∈ K, ∀ y ∈ K, -s x - ε / 2 * ‖x‖^2 +
      inner ℝ (p x - ε • x) (y - x) ≤ -s y - ε / 2 * ‖y‖^2 := by
  intro x hx y hy
  have hh := hF x hx y hy
  have hid : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq x,
      ← real_inner_self_eq_norm_sq (y - x), inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm y x]
    ring
  have hp' : s x * inner ℝ (p x) (y - x) =
      inner ℝ x (y - x) + inner ℝ (u x) (y - x) := by
    rw [← real_inner_smul_left, hp x hx, inner_add_left]
  have hd : inner ℝ (p x) (y - x) + ε / 2 * ‖y - x‖ ^ 2 ≤ s x - s y := by
    apply (mul_le_mul_iff_right₀ (hs x hx)).mp
    have hc := mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg ‖y - x‖)
    linarith only [hh, hid, hp', hc, hsq x hx, hsq y hy, sq_nonneg (s x - s y)]
  rw [inner_sub_left, real_inner_smul_left]
  linarith only [hd, congrArg (fun t : ℝ => ε * t) hid]

end Crossing.Jacobian
