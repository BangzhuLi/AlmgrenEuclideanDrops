import Frontier.LayerCutoff

/-! Recover an interior bound from a one-sided exterior bound, without
choosing a special profile. The point on the opposite ray is tested at
a smaller depth when the interior point is far from the boundary. -/
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {t : Model.X n} {A B h : ℝ}

theorem LayerCutoff.central (P : LayerCutoff K t A B) (hB : 0 ≤ B)
    {z v : Model.X n} (hz : P.τ z = 0) (hh : B * ‖v‖ ≤ 1/4) :
    |P.τ (z+v)| ≤ |P.τ (z-v)| + ‖v‖/2 := by
  have H (w : Model.X n) (hw : ‖w‖ = ‖v‖) :
      |P.τ (z+w) - fderiv ℝ P.τ z w| ≤ (1/4) * ‖v‖ := by
    have hc (y) (hy : y ∈ closedBall z ‖v‖) :
        ‖fderiv ℝ P.τ y - fderiv ℝ P.τ z‖ ≤ 1/4 := by
      rw [mem_closedBall,dist_eq_norm] at hy
      exact (P.grad_clip z y).trans
        ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hy) hB).trans hh)
    have hw' : z+w ∈ closedBall z ‖v‖ := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,hw]
    have he := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => P.smooth.differentiable one_ne_zero y) hc
      (mem_closedBall_self (norm_nonneg _)) hw'
    simpa only [hz,sub_zero,add_sub_cancel_left,Real.norm_eq_abs,hw] using he
  have h₁ := abs_le.mp (H v rfl)
  have h₂ := abs_le.mp (H (-v) (norm_neg v))
  rw [← sub_eq_add_neg,map_neg] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,le_abs_self (P.τ (z-v))],
    by linarith only [h₁.2,h₂.2,neg_le_abs (P.τ (z-v))]⟩

theorem LayerCutoff.inner (P : LayerCutoff K t A B)
    (hn : 1 ≤ n) (hk : Model.body K) (hB : 0 ≤ B)
    {x : Model.X n} (hx : x ∈ K) (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (hl : h ≤ -signedSupport K x) (hs : B*h ≤ 1/4) :
    h/2 ≤ |P.τ (x+t)| := by
  obtain ⟨e,he⟩ := signedSupport_max hn hk x
  let y := x - signedSupport K x • e
  let v := h • e
  have hy : Outer K y e := signedMax_outer hk he
  have hv : ‖v‖ = h := by rw [show v = h • e from rfl,norm_smul_of_nonneg h₀,he.1,mul_one]
  have hh : h ≤ outerHeight K t ((y+t)+v) := by
    unfold outerHeight
    rw [show y+t+v-t=y+v by abel]
    refine le_min h₁ ((le_trans ?_ (le_signedSupport hk he.1 (y+v))).trans (le_max_right _ _))
    unfold v
    rw [bodySupport_outer hk hy,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he.1]
    linarith only
  have hp : h ≤ |P.τ ((y+t)+v)| := by
    have hsq := (pow_le_pow_left₀ h₀ hh 2).trans (P.cover _)
    nlinarith only [hsq,sq_abs (P.τ ((y+t)+v)),abs_nonneg (P.τ ((y+t)+v)),h₀]
  have hz := P.central hB (P.zero _ (outer_on_frontier hy)) (v := v) (by rwa [hv])
  rw [hv,show y+t-v=y-v+t by abel] at hz
  have hd : signedSupport K (y-v) = -h := by
    have hlow := le_signedSupport hk he.1 (y-v)
    rw [bodySupport_outer hk hy,inner_sub_right,show v = h • e from rfl,
      real_inner_smul_right,real_inner_self_eq_norm_sq,he.1] at hlow
    have hu := (lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) (y-v) x)
    have heq : y-v-x = (-signedSupport K x-h) • e := by
      rw [sub_smul,neg_smul]
      unfold y v
      abel
    rw [NNReal.coe_one,one_mul,Real.norm_eq_abs,heq,norm_smul_of_nonneg (sub_nonneg.mpr hl),
      he.1,mul_one] at hu
    linarith only [hlow,(abs_le.mp hu).2]
  have hw := (signedSupport_nonpos_iff hn hk).mp (hd.le.trans (neg_nonpos.mpr h₀))
  have hm := P.mono _ hx _ hw
  rw [hd,max_eq_left (by linarith only [hl])] at hm
  rw [abs_of_nonpos (P.inside _ hw)] at hz
  linarith only [hz,hp,hm,neg_le_abs (P.τ (x+t))]

/-- Uniform domination on both sides, including deep interior points. -/
theorem LayerCutoff.bilateral (P : LayerCutoff K t A B)
    (hn : 1 ≤ n) (hk : Model.body K) (hB : 0 ≤ B) (y : Model.X n) :
    min 1 |signedSupport K (y-t)| ≤ (2*(4*B+1)) * |P.τ y| := by
  let x := y-t
  let w := min 1 |signedSupport K x|
  have hw : 0 ≤ w := le_min zero_le_one (abs_nonneg _)
  have hw₁ : w ≤ 1 := min_le_left _ _
  have hb : 1 ≤ 4*B+1 := by linarith only [hB]
  have hd : 0 < 4*B+1 := one_pos.trans_le hb
  rcases le_total (signedSupport K x) 0 with hi|he
  · have hm : w ≤ -signedSupport K x := by
      unfold w
      rw [abs_of_nonpos hi]
      exact min_le_right _ _
    let a := w/(4*B+1)
    have ha : 0 ≤ a := div_nonneg hw hd.le
    have ha' : a ≤ w := div_le_self hw hb
    have hs : B*a ≤ 1/4 := by
      unfold a
      rw [← mul_div_assoc,div_le_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_left hw₁ hB]
    have hi' := P.inner hn hk hB ((signedSupport_nonpos_iff hn hk).mp hi) ha
      (ha'.trans hw₁) (ha'.trans hm) hs
    rw [show x+t=y from sub_add_cancel y t] at hi'
    have ha'' : a*(4*B+1) = w := div_mul_cancel₀ _ hd.ne'
    change w ≤ _
    linarith only [ha'',mul_le_mul_of_nonneg_right hi' hd.le]
  · have hm : w = outerHeight K t y := by
      change min 1 |signedSupport K x| = min 1 (max 0 (signedSupport K x))
      rw [abs_of_nonneg he,max_eq_right he]
    have hx : w^2 ≤ P.τ y ^ 2 := by rw [hm];exact P.cover y
    have hq : w ≤ |P.τ y| := by nlinarith only [hx,sq_abs (P.τ y),abs_nonneg (P.τ y),hw]
    exact hq.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hb]))

end Crossing.Contact
end
