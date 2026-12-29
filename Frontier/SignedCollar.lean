module

public import Frontier.SignedSupport

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {x y u v : Model.X n} {r : ℝ}

/-- At a maximizing direction the inner ball controls the entire
directional deficit. The estimate holds even at deep interior points. -/
theorem signedMax_gap (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hx : SignedMax K x u) (hv : ‖v‖ = 1) :
    (r + signedSupport K x) / 2 * ‖u-v‖^2 ≤
      signedSupport K x - (inner ℝ v x - bodySupport K v) := by
  have h := bodySupport_width hk hr (hs _ _ (signedMax_outer hk hx)) v
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    hv,real_inner_comm u v] at h
  rw [norm_sub_sq_real,hx.1,hv]
  linarith only [h]

theorem signedMax_strong (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hx : SignedMax K x u) (hy : SignedMax K y v) :
    ((r + signedSupport K x) / 2 + (r + signedSupport K y) / 2) * ‖u-v‖^2 ≤
      inner ℝ (u-v) (x-y) := by
  have h := signedMax_gap hk hr hs hx hy.1
  have h' := signedMax_gap hk hr hs hy hx.1
  rw [norm_sub_rev] at h'
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  rw [hx.2] at h ⊢
  rw [hy.2] at h' ⊢
  linarith only [h,h']

/-- On the outer side and within half the rolling radius inside, any
maximizing direction is unique and depends Lipschitzly on the point. -/
theorem signedMax_lipschitz (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hx : SignedMax K x u) (hy : SignedMax K y v)
    (hxt : -(r/2) < signedSupport K x) (hyt : -(r/2) < signedSupport K y) :
    r / 2 * ‖u-v‖ ≤ ‖x-y‖ := by
  by_cases h : u-v = 0
  · rw [h,norm_zero,mul_zero]
    exact norm_nonneg _
  have he : r/2 ≤ (r+signedSupport K x)/2 + (r+signedSupport K y)/2 := by
    linarith only [hxt,hyt]
  have hh := (mul_le_mul_of_nonneg_right he (sq_nonneg (‖u-v‖))).trans
    ((signedMax_strong hk hr hs hx hy).trans (real_inner_le_norm _ _))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  linarith only [hh]

/-- A one-sided quadratic bound valid for arbitrary test point y, with
curvature controlled by the remaining radius at x. -/
theorem signedMax_quadratic (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hx : SignedMax K x u) (hxt : -r < signedSupport K x)
    (y : Model.X n) :
    signedSupport K y - signedSupport K x - inner ℝ u (y-x) ≤
      ‖y-x‖^2 / (2*(r+signedSupport K x)) := by
  obtain ⟨v,hv⟩ := signedSupport_max hn hk y
  have h := signedMax_gap hk hr hs hx hv.1
  rw [norm_sub_rev] at h
  have hl := real_inner_le_norm (v-u) (y-x)
  rw [inner_sub_left,inner_sub_right] at hl
  let R := r + signedSupport K x
  have hR : 0 < R := by unfold R; linarith only [hxt]
  have hq : signedSupport K y - signedSupport K x - inner ℝ u (y-x) ≤
      ‖v-u‖ * ‖y-x‖ - R / 2 * ‖v-u‖^2 := by
    unfold R
    rw [hv.2]
    linarith only [h,hl]
  refine hq.trans ?_
  change _ ≤ ‖y-x‖^2 / (2 * R)
  rw [le_div_iff₀ (by positivity : 0 < 2 * R)]
  linarith only [sq_nonneg (R * ‖v-u‖ - ‖y-x‖)]

end Crossing.Contact
end
