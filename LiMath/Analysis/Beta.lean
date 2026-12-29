module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Quadratic approximation and derivative bounds for the radial scaling
factor. Both bounds hold uniformly on a positive half-line for every
real regularization parameter, including zero. -/

namespace LiMath.Analysis

noncomputable def radialFactor (δ r : ℝ) : ℝ := r / Real.sqrt (r^2 + δ^2)

variable {δ r s m : ℝ}

private theorem radial_lower (δ : ℝ) (hr : 0 < r) : r ≤ Real.sqrt (r^2 + δ^2) :=
  (Real.sqrt_sq hr.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))

/-- The defect is a quotient with an explicit factor of δ². -/
theorem radialFactor_defect (δ : ℝ) (hr : 0 < r) :
    1 - radialFactor δ r =
      δ^2 / (Real.sqrt (r^2 + δ^2) * (Real.sqrt (r^2 + δ^2) + r)) := by
  have hp : 0 < Real.sqrt (r^2 + δ^2) := hr.trans_le (radial_lower δ hr)
  unfold radialFactor
  field_simp
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ r^2 + δ^2)]

/-- Uniform error away from radius zero. -/
theorem radialFactor_error (hm : 0 < m) (hr : m ≤ r) :
    |1 - radialFactor δ r| ≤ δ^2 / m^2 := by
  have h : m ≤ Real.sqrt (r^2 + δ^2) := hr.trans (radial_lower δ (hm.trans_le hr))
  have hp := hm.trans_le hr
  rw [radialFactor_defect δ hp, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
  rw [sq]
  exact mul_le_mul h (h.trans (le_add_of_nonneg_right hp.le)) hm.le (hm.trans_le h).le

/-- The derivative formula holds also when δ vanishes. -/
theorem hasDerivAt_radialFactor (δ : ℝ) (hr : 0 < r) :
    HasDerivAt (radialFactor δ) (δ^2 / Real.sqrt (r^2 + δ^2)^3) r := by
  have hp : 0 < r^2 + δ^2 := by positivity
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hd := ((hasDerivAt_pow 2 r).add_const (δ^2)).sqrt hp.ne'
  convert (hasDerivAt_id' r).fun_div hd hs using 1
  · rfl
  norm_num only
  field_simp
  linarith only [Real.sq_sqrt hp.le]

/-- Nonnegativity and a uniform derivative bound on [m,∞). -/
theorem radialFactor_deriv_bounds (δ : ℝ) (hm : 0 < m) (hr : m ≤ r) :
    0 ≤ deriv (radialFactor δ) r ∧ deriv (radialFactor δ) r ≤ δ^2 / m^3 := by
  have hp := hm.trans_le hr
  rw [(hasDerivAt_radialFactor δ hp).deriv]
  exact ⟨by positivity, div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
    (pow_le_pow_left₀ hm.le (hr.trans (radial_lower δ hp)) _)⟩

/-- The Lipschitz constant is itself of order δ². -/
theorem radialFactor_lip (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) :
    |radialFactor δ r - radialFactor δ s| ≤ (δ^2 / m^3) * |r-s| := by
  have hd : ∀ t ∈ Set.Ici m, DifferentiableAt ℝ (radialFactor δ) t :=
    fun _ ht => (hasDerivAt_radialFactor δ (hm.trans_le ht)).differentiableAt
  have hb : ∀ t ∈ Set.Ici m, ‖deriv (radialFactor δ) t‖ ≤ δ^2 / m^3 := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := radialFactor_deriv_bounds δ hm (show m ≤ t from ht)
    rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  simpa only [Real.norm_eq_abs] using
    (convex_Ici m).norm_image_sub_le_of_norm_deriv_le hd hb
      (show s ∈ Set.Ici m from hs) (show r ∈ Set.Ici m from hr)

end LiMath.Analysis
