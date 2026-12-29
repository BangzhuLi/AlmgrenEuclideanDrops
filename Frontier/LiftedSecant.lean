module

public import Frontier.CollarField

@[expose] public section

/-! Keep the height coordinate of the lifted chord. The bound is
uniform near the equator, independent of the smoothing parameter. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_secant (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K)
    (hM : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M) :
    let s := height (envelope K) δ
    let p := slope (envelope K) u δ
    ‖x-y‖^2 + (s x - s y)^2 ≤
      2 * M * (inner ℝ (normal (p x)) (x-y) + reciprocalW (p x) * (s x - s y)) := by
  intro s p
  have hs : 0 < s x := envelope_height_positive hk hδ hx
  have hsq (v) (hv : v ∈ K) : (s v)^2 = -2 * envelope K v - ‖v‖^2 + δ^2 :=
    Real.sq_sqrt (by nlinarith [envelope_le hk.1 v hv])
  have hid : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq x,
      ← real_inner_self_eq_norm_sq (y - x), inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm y x]
    ring
  have hp : s x * inner ℝ (p x) (y - x) =
      inner ℝ x (y - x) + inner ℝ (u x) (y - x) := by
    have h : s x • p x = x + u x := smul_inv_smul₀ hs.ne' _
    rw [← real_inner_smul_left,h,inner_add_left]
  let b := inner ℝ (normal (p x)) (x-y) + reciprocalW (p x) * (s x - s y)
  have he : W (p x) * b = -inner ℝ (p x) (y-x) + (s x - s y) := by
    unfold b normal reciprocalW
    rw [real_inner_smul_left, ← mul_add, mul_inv_cancel_left₀ (W_pos _).ne',
      ← inner_neg_right,neg_sub]
  have hle : ‖x-y‖^2 + (s x - s y)^2 ≤ 2 * (s x * W (p x)) * b := by
    rw [mul_assoc 2,mul_assoc (s x),he,norm_sub_rev]
    linarith only [hu x hx y hy,hid,hp,hsq x hx,hsq y hy]
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hle)
    (mul_pos two_pos (mul_pos hs (W_pos _)))
  exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM zero_le_two) hb)

end Crossing.Contact
end
