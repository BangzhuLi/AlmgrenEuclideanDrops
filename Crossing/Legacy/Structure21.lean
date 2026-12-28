import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- R21 supplementary scalar steps. See archive for the original. -/
namespace Structure21

theorem penalty_tail {M t j : ℝ} (_hj : 0 < j) (hM : 0 ≤ M) (ht : M / j ≤ t) :
    M*t ≤ 2*M*t - M^2/j := by
  have ha := mul_le_mul_of_nonneg_left ht hM
  rw [← mul_div_assoc, ← sq] at ha
  linarith

theorem outside_gain {a c N C : ℝ} (h : 4*C + 1 ≤ N*c) :
    a^2 ≤ - C * (2*a)^2 + N*c*a^2 := by
  have ha := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  nlinarith

theorem signed_cubic {c : ℝ} (h : ∀ t : ℝ, 0 ≤ c*t^3) : c = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  norm_num at h₁ h₂
  linarith

theorem matrix_coeff {u v w : ℝ} :
    ((-(28:ℝ)*u^3/27+4*u*v/3-w/3) - u*(-v/3+4*u^2/9))/5 =
    -(40*u^3-45*u*v+9*w)/135 := by
  ring

end Structure21
