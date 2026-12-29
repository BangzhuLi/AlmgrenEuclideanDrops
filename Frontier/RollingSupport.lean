module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

@[expose] public section
open Set
noncomputable section
namespace Crossing.Contact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : E → ℝ} {r : ℝ}

/-- A support at a unit direction remains a support after subtracting
the radius times the norm and translating the contact point inward.
Only convexity of the corrected function is required. -/
theorem rolling_support_contact (hr : 0 < r)
    (hcv : ConvexOn ℝ univ (fun x => h x - r * ‖x‖))
    (p u : E) (hu : ‖u‖ = 1)
    (hsup : ∀ v, inner ℝ v p ≤ h v) (ht : h u = inner ℝ u p) :
    ∀ v : E, inner ℝ v (p - r • u) + r * ‖v‖ ≤ h v := by
  intro v
  rw [inner_sub_right, real_inner_smul_right]
  by_contra! hbad
  let a := inner ℝ v p - r * inner ℝ v u + r * ‖v‖ - h v
  let b := r/2 * ‖v-u‖^2
  have ha : 0 < a := sub_pos.mpr hbad
  have hb : 0 < b + 1 := by unfold b; positivity
  obtain ⟨t,ht₀,hsize⟩ := exists_between (lt_min one_pos (div_pos ha hb))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hsize
  have hsmall : t * b < a := by linarith only [(lt_div_iff₀ hb).mp ht₂, ht₀]
  let w := (1-t) • u + t • v
  have hw : ‖w-u‖^2 = t^2 * ‖v-u‖^2 := by
    rw [show w-u = t • (v-u) by unfold w; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht₀, mul_pow]
  have hinner (y : E) : inner ℝ w y = (1-t) * inner ℝ u y + t * inner ℝ v y := by
    unfold w
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hn : ‖w‖ ≤ 1 + t * (inner ℝ v u - 1) + t^2 * ‖v-u‖^2 / 2 := by
    rw [norm_sub_sq_real, hinner, real_inner_self_eq_norm_sq, hu] at hw
    linarith only [hw, sq_nonneg (‖w‖ - 1)]
  have hc : h w - r * ‖w‖ ≤ (1-t) * (h u - r * ‖u‖) + t * (h v - r * ‖v‖) :=
    hcv.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr ht₁.le) ht₀.le (by ring)
  rw [hu, ht] at hc
  have hs := hsup w
  rw [hinner] at hs
  have he := mul_lt_mul_of_pos_left hsmall ht₀
  unfold a b at he
  linarith only [he, hs, hc, mul_le_mul_of_nonneg_left hn hr.le]

end Crossing.Contact
end