module

public import Frontier.VariationUpper

@[expose] public section

/-! Moving a short distance along the difference of two unit vectors
exits a support plane yet lowers the original signed distance. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open scoped Pointwise
variable {φ : Model.X n → ℝ} {M A ρ : ℝ} {v : Model.X n}


theorem support_probe_outside {E : Set (Model.X n)} (ho : Outer E x v)
    (hu : ‖u‖ = 1) (hne : v ≠ u) (hρ : 0 < ρ) :
    x + ρ • (v-u) ∉ E := by
  intro hy
  have h := ho.2.2 _ hy
  rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    ho.2.1] at h
  have hh := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real,ho.2.1,hu] at hh
  exact (mul_pos hρ (show 0 < (1:ℝ)^2 - inner ℝ v u by linarith only [hh])).not_ge h

theorem signedSupport_probe_drop (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hu : SignedMax K x u) (hv : ‖v‖ = 1)
    (hx : -(r/2) < signedSupport K x) (hρ : 0 < ρ) (hρr : 4*ρ ≤ r) :
    signedSupport K (x + ρ • (v-u)) ≤ signedSupport K x - ρ/4 * ‖v-u‖^2 := by
  have h := signedMax_quadratic hn hk hr hs hu (by linarith) (x + ρ • (v-u))
  rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at h
  have hi : inner ℝ u (v-u) = -(‖v-u‖^2/2) := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,hu.1,hv,real_inner_comm v u]
    ring
  rw [hi] at h
  have hb : (ρ * ‖v-u‖)^2 / (2*(r+signedSupport K x)) ≤ ρ/4 * ‖v-u‖^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*(r+signedSupport K x))]
    have hc : 0 ≤ 2*(r+signedSupport K x)-4*ρ := by linarith
    linarith only [mul_nonneg (mul_nonneg hρ.le (sq_nonneg ‖v-u‖)) hc]
  linarith only [h,hb]

theorem support_probe_near (hn : 1 ≤ n) (hk : Model.body K)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : |signedSupport K x| ≤ 1/2) (hρ : 0 < ρ) (hρ1 : 4*ρ ≤ 1) :
    x + ρ • (v-u) ∈ K + closedBall (0 : Model.X n) 1 := by
  obtain ⟨p,hp,he,_⟩ := signedSupport_nearest hn hk x
  let y := x + ρ • (v-u)
  refine mem_add.mpr ⟨p,hk.1.isClosed.frontier_subset hp,y-p,?_,add_sub_cancel _ _⟩
  rw [mem_closedBall,dist_zero_right]
  have hw := norm_sub_le v u
  rw [hv,hu] at hw
  have hy := norm_sub_le_norm_sub_add_norm_sub y x p
  unfold y at hy
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,he] at hy
  unfold y
  linarith only [hy,hx,hρ1,mul_le_mul_of_nonneg_left hw hρ.le]


end Crossing.Contact
end
