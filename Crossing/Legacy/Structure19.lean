import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- R19 supplementary scalar steps. See archive for the original. -/
namespace Structure19

theorem cancel_trace (L M N LM LN n b f a : ℝ) :
    LN - L + LM - L + (f - L + a) * (M - n) =
    (LM + LN - 2 * L - b * (M + N - 2 * n)) +
    b * (N - n) + (b + f + a - L) * (M - n) := by
  ring

theorem keep_inverse (E mixed b f a L M N n : ℝ)
    (hm : 0 ≤ mixed) (ht : n ≤ M) (ha : 0 ≤ b + f + a - L)
    (he : E = mixed + b * (N - n) + (b + f + a - L) * (M - n)) :
    b * (N - n) ≤ E := by
  rw [he]
  have hh := mul_nonneg ha (sub_nonneg.mpr ht)
  linarith

theorem inverse_trace_gain (r R t f e : ℝ)
    (hr : 0 < r) (hR : R ≤ r) (hf : 0 ≤ f)
    (h : r * t ≤ R * f + r * e) : t ≤ f + e := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_right hR hf]

theorem pressure_difference (P Q A B X Y : ℝ)
    (h : P + A = Q + B) :
    (2 * P + 3 * A + X) - (2 * Q + 3 * B + Y) = A + X - (B + Y) := by
  linarith

theorem zero_two_losses (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 0) : a = 0 ∧ b = 0 := by
  constructor <;> linarith

end Structure19
