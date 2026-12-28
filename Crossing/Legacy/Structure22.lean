import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- R22 supplementary scalar steps. See archive for the original. -/
namespace Structure22

theorem inverseWeight {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ δ) :
    δ^2 ≤ (δ+a)*(δ+b) := by
  nlinarith [mul_nonneg hd ha, mul_nonneg hd hb, mul_nonneg ha hb]

theorem acuteNormals {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    2*(1-c) ≤ 2*(1-c^2) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem driftAbsorption {a x y : ℝ} (ha : 0 < a) :
    2*x*y ≤ a*x^2+y^2/a := by
  have h : 2*x*y - a*x^2 ≤ y^2/a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [sq_nonneg (a*x-y)]
  linarith

theorem scaleComparison {h P m C s : ℝ}
    (hh : 0 ≤ h) (hm : m ≤ C*h) (hs : 0 ≤ s) (hC : 2*s*C ≤ 1)
    (ht : h ≤ P + s*m) : h ≤ 2*P := by
  have h1 := mul_le_mul_of_nonneg_left hm hs
  have h2 := mul_le_mul_of_nonneg_right hC hh
  nlinarith

end Structure22
