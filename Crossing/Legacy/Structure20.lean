import LiMath.Aggregation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- R20 supplementary scalar steps. See archive for the original. -/
namespace Structure20
open scoped BigOperators

theorem mean_lower {ι : Type*} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hs : ∑ i ∈ s, a i ≤ (s.card : ℝ))
    (hprod : t < 1 → 1 < ∏ i ∈ s, a i) : 1 ≤ t := by
  by_contra! h
  exact (not_lt_of_ge (LiMath.Aggregation.normalized_amgm s a ha hs)) (hprod h)

theorem reassigned_mass (v a : ℝ) (hv : 0 < v) :
    (1 - a / v) * a = (a / v) * (v - a) := by
  field_simp

theorem interior_margin {r R m d t f b : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hm : 0 ≤ m) (hd : 0 ≤ d)
    (ht : r*(t - b - f) ≤ -R*m*d/4) :
    m*d/4 ≤ b + f - t := by
  have hc := mul_le_mul_of_nonneg_right hR (mul_nonneg hm hd)
  apply le_of_mul_le_mul_left _ hr
  nlinarith

theorem retained_loss (A B L T c : ℝ) (hc : 0 < c)
    (h : A - c * B ≤ L - c * T) : T ≤ B + (L - A) / c := by
  have hx : (T - B) * c ≤ L - A := by linarith
  have hy := (le_div_iff₀ hc).mpr hx
  linarith

end Structure20
