module

public import Frontier.LiftedFoot

@[expose] public section

/-! A regularized slope sees the signed depth on the squared vertical scale. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_forward (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M) :
    let s := height (envelope K) δ
    let p := slope (envelope K) u δ
    inner ℝ (normal (p x)) (y-x) ≤ reciprocalW (p x) * (s x - s y) ∧
    inner ℝ (normal (p x)) (y-x) ≤ M * reciprocalW (p x)^2 := by
  intro s p
  have hs : 0 < s x := envelope_height_positive hk hδ hx
  have ht : 0 < s y := envelope_height_positive hk hδ hy
  have h : inner ℝ (p x) (y-x) + (s x)⁻¹ / 2 * ‖y-x‖^2 ≤ s x - s y :=
    collar_secant hk hu hδ hx hy
  have hl : inner ℝ (normal (p x)) (y-x) ≤ reciprocalW (p x) * (s x - s y) := by
    rw [normal,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))).trans h)
      (reciprocalW_pos _).le
  refine ⟨hl,hl.trans ?_⟩
  have hs' : s x ≤ M * reciprocalW (p x) := by
    rw [reciprocalW,← div_eq_mul_inv,le_div_iff₀ (W_pos _)]
    exact ha
  rw [sq,← mul_assoc,mul_comm (reciprocalW (p x))]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ ht.le).trans hs') (reciprocalW_pos _).le

theorem lifted_depth (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K)
    (hr : K ⊆ closedBall (0 : Model.X n) r)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M) :
    -signedSupport K x ≤ (M+2*r) * reciprocalW (slope (envelope K) u δ x)^2 := by
  let p := slope (envelope K) u δ x
  let d := -signedSupport K x
  have hd : 0 ≤ d := neg_nonneg.mpr ((signedSupport_nonpos_iff hn hk).mpr hx)
  have hD : d ≤ 2*r := by
    obtain ⟨e,he⟩ := signedSupport_max hn hk x
    have hp := mem_closedBall.mp (hr (signedMax_outer hk he).1)
    have hx' := mem_closedBall.mp (hr hx)
    rw [dist_zero_right] at hp hx'
    have hv := norm_sub_le x (x - signedSupport K x • e)
    rw [sub_sub_cancel,norm_smul,he.1,mul_one,Real.norm_eq_abs,abs_of_nonpos
      ((signedSupport_nonpos_iff hn hk).mpr hx)] at hv
    exact hv.trans (by linarith only [hp,hx'])
  have hy : x + d • normal p ∈ K := by
    apply signed_depth_ball hn hk
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (norm_normal_lt_one _).le
  have hp : inner ℝ (normal p) (x + d • normal p - x) ≤ M * reciprocalW p ^ 2 :=
    (lifted_forward hk hu hδ hx hy ha).2
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  change d ≤ (M+2*r) * reciprocalW p ^ 2
  linarith only [hp,congrArg (d * ·) (reciprocalW_sq p),
    mul_le_mul_of_nonneg_right hD (sq_nonneg (reciprocalW p))]

end Crossing.Contact
end
