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
  {h : E → ℝ} {c δ : ℝ}

private theorem support_add_le
    (hom : ∀ (r : ℝ), 0 < r → ∀ v : E, h (r • v) = r * h v)
    (hcv : ConvexOn ℝ univ h) (v w : E) :
    h (v+w) ≤ h v + h w := by
  have h₁ : h ((1/2 : ℝ) • v + (1/2 : ℝ) • w) ≤ (1/2 : ℝ) * h v + (1/2 : ℝ) * h w :=
    hcv.2 (mem_univ v) (mem_univ w) (by norm_num) (by norm_num) (by norm_num)
  rw [← smul_add, hom _ (by norm_num)] at h₁
  linarith only [h₁]

private theorem support_norm_bound {x d b : ℝ} (hd : 1/2 ≤ d)
    (he : x^2 = d^2 + b^2) : x ≤ d + b^2 := by
  by_contra! ht
  have hdx : d < x := by linarith only [ht, sq_nonneg b]
  nlinarith only [he, ht, mul_nonneg (sub_nonneg.mpr hdx.le)
    (show 0 ≤ x + d - 1 by linarith only [hd, hdx])]

private theorem support_mid_tangent
    (hom : ∀ (r : ℝ), 0 < r → ∀ v : E, h (r • v) = r * h v)
    (hmid : ∀ u e : E, ‖u‖ = 1 → ‖e‖ = 1 → inner ℝ u e = 0 →
      ∀ s : ℝ, 0 < s → s < δ → c * s^2 ≤ h (u+s•e) + h (u-s•e) - 2*h u)
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ < δ) (ho : inner ℝ u w = 0) :
    c/2 * ‖w‖^2 ≤ h ((2 : ℝ) • u + w) + h ((2 : ℝ) • u - w) - 4*h u := by
  by_cases h₀ : w = 0
  · rw [h₀, norm_zero, add_zero, sub_zero, hom _ (by norm_num)]
    linarith
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h₀
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    rw [show e = ‖w‖⁻¹ • w by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have he₀ : inner ℝ u e = 0 := by simp [e,real_inner_smul_right,ho]
  have hm := hmid u e hu he he₀ (‖w‖/2) (half_pos hp) (by linarith)
  have hew : (2 : ℝ) • ((‖w‖/2) • e) = w := by
    unfold e
    rw [smul_smul, smul_smul, show 2 * (‖w‖/2) = ‖w‖ by ring,
      mul_inv_cancel₀ hp.ne', one_smul]
  have hl := hom 2 (by norm_num) (u + (‖w‖/2) • e)
  have hr := hom 2 (by norm_num) (u - (‖w‖/2) • e)
  rw [smul_add, hew] at hl
  rw [smul_sub, hew] at hr
  linarith only [hm, hl, hr]

/-- Transfer an angular midpoint bound to all sufficiently small increments.
Subadditivity pads both endpoints onto a common tangent hyperplane at 2u.
No second derivatives or singular Hessian estimates are required. -/
theorem support_midpoint_unit (hc : 0 < c) (hd : 0 < δ)
    (hom : ∀ (r : ℝ), 0 < r → ∀ v : E, h (r • v) = r * h v)
    (hcv : ConvexOn ℝ univ h)
    (hmid : ∀ u e : E, ‖u‖ = 1 → ‖e‖ = 1 → inner ℝ u e = 0 →
      ∀ s : ℝ, 0 < s → s < δ → c * s^2 ≤ h (u+s•e) + h (u-s•e) - 2*h u)
    (u z : E) (hu : ‖u‖ = 1) (hz : ‖z‖ < min (1/2) δ) :
    2 * (h u - c/8 * ‖u‖) ≤
      (h (u+z) - c/8 * ‖u+z‖) + (h (u-z) - c/8 * ‖u-z‖) := by
  let a := inner ℝ u z
  let w := z - a • u
  have ha : |a| ≤ ‖z‖ := by simpa [hu,a] using abs_real_inner_le_norm u z
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp (ha.trans_lt (lt_min_iff.mp hz).1)
  have ho : inner ℝ u w = 0 := by
    rw [show w = z - a • u by rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    change a - a * (1 : ℝ)^2 = 0
    ring
  have hw : ‖w‖^2 = ‖z‖^2 - a^2 := by
    rw [show w = z - a • u by rfl, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm u z, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
    change ‖z‖^2 - 2 * (a * a) + a^2 = _
    ring
  have hwd : ‖w‖ < δ := by
    nlinarith only [hw, hd, norm_nonneg z, sq_nonneg a, (lt_min_iff.mp hz).2]
  have hm := support_mid_tangent hom hmid u w hu hwd ho
  have h₁ := support_add_le hom hcv (u+z) ((1-a) • u)
  have h₂ := support_add_le hom hcv (u-z) ((1+a) • u)
  rw [show u+z+(1-a) • u = (2 : ℝ) • u + w by unfold w; module,
    hom _ (by linarith only [ha₂])] at h₁
  rw [show u-z+(1+a) • u = (2 : ℝ) • u - w by unfold w; module,
    hom _ (by linarith only [ha₁])] at h₂
  have hn₁ : ‖u+z‖ ≤ (1+a) + ‖w‖^2 := by
    apply support_norm_bound (by linarith only [ha₁])
    rw [norm_add_sq_real, hu, hw]
    unfold a
    ring
  have hn₂ : ‖u-z‖ ≤ (1-a) + ‖w‖^2 := by
    apply support_norm_bound (by linarith only [ha₂])
    rw [norm_sub_sq_real, hu, hw]
    unfold a
    ring
  rw [hu]
  linarith only [h₁,h₂,hm,mul_le_mul_of_nonneg_left hn₁ hc.le,
    mul_le_mul_of_nonneg_left hn₂ hc.le, mul_nonneg hc.le (sq_nonneg ‖w‖)]

end Crossing.Contact
end
