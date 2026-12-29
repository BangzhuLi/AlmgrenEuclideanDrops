module

public import Frontier.OuterGradient
public import Frontier.OuterAmplitude
public import Frontier.OuterTransfer

@[expose] public section

/-! Positive-part flux to control the first exterior moment. The test field
vanishes inside the convex body, and the estimate uses no inner regularity. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {F : Model.X n → ℝ} {p : Model.X n}
    {r R a : ℝ}

theorem outer_flux_of_minorant (hf : ContDiff ℝ 2 F) (hc : ConvexOn ℝ univ F)
    (hl : LipschitzWith 1 F) (hp : F p ≤ -r) (hr : 0 < r)
    (hR : 0 < R) (hsub : ∀ x, signedSupport K x ≤ 1 → ‖x-p‖ ≤ R)
    (ha : 0 < a) (hmin : ∀ x, F x ≤ signedSupport K x)
    (hclose : ∀ x, signedSupport K x ≤ F x + 2*a) :
    ∃ V : Model.X n → Model.X n, ContDiff ℝ 1 V ∧
      (∀ x, ‖V x‖ ≤ (outerHeight K 0 x)^2) ∧
      ∀ x, outerHeight K 0 x ≤ (2 / (r/R)^2) * traceDiv V x +
        (outerHeight K 0 x)^2 + 3*a := by
  obtain ⟨w,hw,hb,hd,hq⟩ := exists_outer_amplitude ha
  let V := fun x => w (F x) • gradient F x
  have hn (x) : 0 ≤ traceDiv V x := (mul_nonneg (hd (F x)) (sq_nonneg _)).trans
    (convex_flux_trace hf hc hw x (hb _).1)
  refine ⟨V,(hw.comp (hf.of_le (by decide))).smul (smooth_gradient_C1 hf),?_,?_⟩
  · intro x
    have hg : ‖gradient F x‖ ≤ 1 := by simpa using gradient_norm_le_lip hl x
    unfold V outerHeight
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    apply (mul_le_of_le_one_right (hb _).1 hg).trans
    apply (hb _).2.trans
    rcases le_total 1 (max 0 (signedSupport K x)) with h|h
    · rw [min_eq_left h,one_pow]
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (hmin x)) 2)
  · intro x
    have h0 : 0 ≤ 2 / (r/R)^2 * traceDiv V x := mul_nonneg (by positivity) (hn x)
    unfold outerHeight
    rw [sub_zero]
    rcases le_total 1 (signedSupport K x) with h|h
    · rw [min_eq_left (h.trans (le_max_right _ _)),one_pow]
      linarith only [h0,ha]
    rw [min_eq_right (max_le zero_le_one h)]
    rcases le_total (F x) a with hs|hs
    · have hs' : max 0 (signedSupport K x) ≤ 3*a :=
        max_le (by positivity) (by linarith only [hclose x,hs])
      linarith only [hs',h0,sq_nonneg (max 0 (signedSupport K x))]
    have hfx := ha.trans_le hs
    have hm : r/R ≤ ‖gradient F x‖ := by
      have hx := smooth_gradient_support hf hc x p
      rw [← neg_sub x p, inner_neg_right] at hx
      apply (div_le_iff₀ hR).mpr
      refine le_trans ?_ ((real_inner_le_norm (gradient F x) (x-p)).trans
        (mul_le_mul_of_nonneg_left (hsub x h) (norm_nonneg _)))
      linarith only [hx,hp,hfx]
    have hw' := hq (F x) ⟨hs,(hmin x).trans h⟩
    have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
      (hd (F x))).trans (convex_flux_trace hf hc hw x (hb _).1)
    have hh : F x ≤ 2 / (r/R)^2 * traceDiv V x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left he (by norm_num))
    rw [max_eq_right (hfx.le.trans (hmin x))]
    linarith only [hh,hclose x,ha,sq_nonneg (signedSupport K x)]

end Crossing.Contact
end
