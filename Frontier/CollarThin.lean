module

public import Frontier.CollarHeight
public import Frontier.CollarRadial

@[expose] public section

/-! A sufficient collar width fixed before choosing a regularisation. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem collar_scale_lower (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hδ : 0 < δ)
    (ha : 0 < a) (hi : closedBall x a ⊆ K) (hy : y ∈ K) :
    a/2 ≤ height (envelope K) δ y * W (slope (envelope K) u δ y) := by
  let p := slope (envelope K) u δ
  let v := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩
  let w := x + a • v
  have hdist : dist x w = a := by
    rw [dist_comm,dist_eq_norm,show w - x = a • v by unfold w; abel,norm_smul,
      Real.norm_of_nonneg ha.le,show ‖v‖ = 1 from
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one _,mul_one]
  have hx := hi (mem_closedBall_self ha.le)
  have hw : w ∈ K := hi (by rw [mem_closedBall,dist_comm,hdist])
  have hR := chord_bound (envelope_le hk.1) (hu _ hy) hy hx hw
  rw [hdist] at hR
  have hR' := (half_pos ha).trans_le hR
  let s := height (envelope K) δ y
  have hs : 0 < s := envelope_height_positive hk hδ hy
  have hsp : s • p y = y + u y := smul_inv_smul₀ hs.ne' _
  have hsq : s^2 + ‖y + u y‖^2 = radius (envelope K) u y ^ 2 + δ^2 := by
    have hh : s^2 = -2 * envelope K y - ‖y‖^2 + δ^2 :=
      Real.sq_sqrt (by nlinarith [envelope_le hk.1 y hy])
    rw [hh,radius_sq (envelope_le hk.1 y hy)]
    ring
  have hlow : a/2 ≤ s * W (p y) := by
    refine hR.trans (le_of_sq_le_sq ?_ (mul_pos hs (W_pos _)).le)
    rw [(scale_normal hs hR' hsq hsp).1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact hlow

theorem collarTrace_positive {s : ℝ} (hs : 0 < s) (hM : s * W z ≤ M)
    (hQ : ‖z‖^2 + inner ℝ z z ^ 2 ≤ s * inner ℝ z (Q z))
    (htr : inverseCost z Q ≤ C) (hC : 0 ≤ C)
    (ha : 0 < a) (hl : a/2 ≤ s * W z)
    (h : s^2 * (2 + M*C) ≤ (a/2)^2) :
    M⁻¹ ≤ collarTrace z Q := by
  have hm : 0 < M := (mul_pos hs (W_pos _)).trans_le hM
  have hr : (a / 2) * reciprocalW z ≤ s := (mul_inv_le_iff₀ (W_pos z)).mpr hl
  have h₁ := pow_le_pow_left₀ (mul_nonneg (half_pos ha).le (reciprocalW_pos z).le) hr 2
  rw [mul_pow] at h₁
  have h₂ : reciprocalW z ^ 2 * (2 + M*C) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos (half_pos ha) 2)
    rw [mul_one,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h
  have h₃ := mul_le_mul_of_nonneg_left htr (show 0 ≤ M * reciprocalW z^2 by positivity)
  rw [collarTrace_radial,inv_le_iff_one_le_mul₀ hm]
  linarith only [h₂,h₃,reciprocalW_sq z,collar_radial_lower hs hM hQ]

end Crossing.Contact
end
