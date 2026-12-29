module

public import Frontier.Model
public import LiMath.Analysis.HessianSupport
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Global support and coercivity from the uniform Hessian bound. -/
open Set
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {m : ℝ}

/-- Sharp quadratic support at every point, with the model's convention for linear cost. -/
theorem uniform_support (h : Model.uniform g m) (x y : Model.X n) :
    (m / 2) * ‖y - x‖ ^ 2 ≤ g y - g x - Model.linearCost g (x,y) :=
  LiMath.Analysis.quadratic_support_of_hessian_lower (h.2.1.of_le (by decide)) h.2.2 x y

/-- Convexity follows by cancelling both supporting planes at the same barycentre. -/
theorem uniform_convex (h : Model.uniform g m) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hs
  let z := a • x + b • y
  have hu (w : Model.X n) : 0 ≤ g w - g z - inner ℝ (gradient g z) (w-z) :=
    (mul_nonneg (div_nonneg h.1.le (by norm_num)) (sq_nonneg _)).trans (uniform_support h z w)
  have hz : a * inner ℝ (gradient g z) (x-z) + b * inner ℝ (gradient g z) (y-z) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, smul_sub, smul_sub,
      sub_add_sub_comm, ← add_smul, hs, one_smul, show a • x + b • y = z from rfl,
      sub_self, inner_zero_right]
  change g z ≤ a * g x + b * g y
  linarith only [mul_nonneg ha (hu x), mul_nonneg hb (hu y), hz, congrArg (· * g z) hs]

/-- The common lower bound also controls growth at infinity. -/
theorem uniform_growth (h : Model.uniform g m) (y : Model.X n) :
    g 0 - ‖gradient g 0‖ ^ 2 / m + m / 4 * ‖y‖ ^ 2 ≤ g y := by
  have hy := uniform_support h 0 y
  simp only [Model.linearCost, sub_zero] at hy
  have hc : -(‖gradient g 0‖ * ‖y‖) ≤ inner ℝ (gradient g 0) y := by
    apply neg_le_of_abs_le
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have hs : 0 ≤ (m * ‖y‖ - 2 * ‖gradient g 0‖)^2 := sq_nonneg _
  have hm := mul_div_cancel₀ (‖gradient g 0‖ ^ 2) h.1.ne'
  apply le_of_mul_le_mul_left _ h.1
  linarith only [mul_le_mul_of_nonneg_left hy h.1.le, mul_le_mul_of_nonneg_left hc h.1.le,
    hs,hm]

theorem uniform_bddBelow (h : Model.uniform g m) : BddBelow (Set.range g) := by
  refine ⟨g 0 - ‖gradient g 0‖ ^ 2 / m, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg h.1.le (by norm_num)) (sq_nonneg _))).trans (uniform_growth h y)

theorem uniform_potential (h : Model.uniform g m) : Model.potential g := by
  refine ⟨uniform_convex h, ?_⟩
  intro C
  let c := g 0 - ‖gradient g 0‖ ^ 2 / m
  refine ⟨max 1 ((C - c) / (m / 4)), ?_⟩
  intro y hy
  have hm : 0 < m / 4 := div_pos h.1 (by norm_num)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hy
  have hb := (div_le_iff₀ hm).mp h2
  have ht : ‖y‖ ≤ ‖y‖ ^ 2 := by nlinarith only [h1]
  apply le_trans _ (uniform_growth h y)
  change C ≤ c + m / 4 * ‖y‖ ^ 2
  linarith only [hb, mul_le_mul_of_nonneg_left ht hm.le]

end Crossing.Contact
end

