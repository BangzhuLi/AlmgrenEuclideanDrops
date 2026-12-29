module

public import Frontier.ShortChord

@[expose] public section

/-! Uniform estimates cover both short and long chords of contact. -/
open Set
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {y z n u : X} {N : X → X} {D : X →L[ℝ] X} {R B H ρ : ℝ}

theorem P_contract_sq (hn : ‖n‖ = 1) (w : X) : ‖P n w‖^2 ≤ ‖w‖^2 := by
  have h : ‖P n w‖^2 = inner ℝ w (P n w) := by
    rw [← real_inner_self_eq_norm_sq, P_symm n w (P n w),
      ← Module.End.mul_apply, P_sq hn]
  rw [h, P_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm n w]
  nlinarith only [sq_nonneg (inner ℝ n w)]

theorem bend_upper (hn : ‖n‖ = 1) (hD : ‖D‖ ≤ B) (hr : 0 < R)
    (hR : R ≤ H) (w : X) :
    q (bend D R) (P n w) ≤ H * B * ‖w‖^2 := by
  let v := P n w
  have hB := (norm_nonneg D).trans hD
  have hH := hr.le.trans hR
  have hi : inner ℝ v (D v) ≤ B * ‖v‖^2 := by
    calc
      _ ≤ ‖v‖ * ‖D v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖v‖ * (B * ‖v‖) := mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD v) (norm_nonneg _)
      _ = _ := by ring
  change inner ℝ v (R • D v - v) ≤ _
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    _ ≤ R * (B * ‖v‖^2) := (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hi hr.le)
    _ = R * B * ‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hR hB)
      (P_contract_sq hn w) (sq_nonneg _) (mul_nonneg hH hB)

def chordCost (H B ρ : ℝ) := H*B + 4*B^2 + H*B/ρ^2

theorem all_chords_fourth
    (hp : ‖z-y‖ ≤ ρ → ChordPath K N y z B)
    (hD : HasFDerivWithinAt N D (skin K) y) (hb : ‖D‖ ≤ B)
    (hn : ‖N y‖ = 1) (he : ∀ x ∈ K, ‖x+u‖ ≤ R) (hy : y + u = R • N y)
    (hy' : ‖y+u‖ = R) (hz : ‖z+u‖ = R) (hr : 0 < R) (hR : R ≤ H) (hρ : 0 < ρ) :
    q (bend D R) (P (N y) (z-y)) ≤ chordCost H B ρ * ‖z-y‖^4 := by
  have hB := (norm_nonneg D).trans hb
  have hH := hr.le.trans hR
  unfold chordCost
  by_cases h : ‖z-y‖ ≤ ρ
  · have hh := short_chord_fourth (hp h) hD he hy hy' hz hR
    have h1 : 0 ≤ (H*B + 4*B^2) * ‖z-y‖^4 := by positivity
    have h2 : 0 ≤ H*B/ρ^2 * ‖z-y‖^4 := by positivity
    linarith only [hh,h1,h2]
  · have hs := pow_le_pow_left₀ hρ.le (le_of_not_ge h) 2
    calc
      _ ≤ H*B * ‖z-y‖^2 := bend_upper hn hb hr hR _
      _ = (H*B/ρ^2) * (ρ^2 * ‖z-y‖^2) := by
        rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      _ ≤ (H*B/ρ^2) * (‖z-y‖^2 * ‖z-y‖^2) := by gcongr
      _ = (H*B/ρ^2) * ‖z-y‖^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Crossing.Contact
end
