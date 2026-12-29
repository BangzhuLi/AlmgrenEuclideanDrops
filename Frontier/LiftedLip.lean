module

public import Frontier.LiftedExtension
public import Frontier.NormalLip

@[expose] public section

/-! An elementary global Lipschitz constant. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

variable {A : ℝ} {F : Model.X n → ℝ}

theorem liftedDist_le (p q : Model.X n) : liftedDist p q ≤ 2 * ‖p-q‖ := by
  have hz : ‖normal p-normal q‖ ≤ ‖p-q‖ := by
    simpa using lipschitzWith_iff_norm_sub_le.mp (normal_nonexpansive _) p q
  have hl : |W p - W q| ≤ ‖p-q‖ := by
    simpa using lipschitzWith_iff_norm_sub_le.mp (collar_W_lip n) p q
  have hw : |reciprocalW p - reciprocalW q| ≤ |W p - W q| := by
    rw [reciprocalW,reciprocalW,inv_sub_inv (W_pos p).ne' (W_pos q).ne',
      abs_div,abs_of_pos (mul_pos (W_pos _) (W_pos _)),abs_sub_comm (W q)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (collar_W_one _) (collar_W_one _))
  unfold liftedDist
  linarith only [hz,hl,hw]

theorem lifted_extension_lip (hA : 0 ≤ A)
    (hl : ∀ q v, F q - F v ≤ 4*A*reciprocalW q*liftedDist q v) :
    LipschitzWith ⟨8*A,by positivity⟩ F := by
  have h (p q : Model.X n) : F p - F q ≤ 8*A*‖p-q‖ := by
    refine (hl p q).trans ?_
    have hm := mul_le_mul
      (mul_le_of_le_one_right (show 0 ≤ 4*A by positivity) (reciprocalW_le_one p))
      (liftedDist_le p q) (liftedDist_nonneg p q) (by positivity)
    exact hm.trans_eq (by ring)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro p q
  rw [Real.norm_eq_abs,abs_le]
  change -(8*A*‖p-q‖) ≤ _ ∧ _ ≤ 8*A*‖p-q‖
  exact ⟨by have ha := h q p; rw [norm_sub_rev] at ha; linarith only [ha],h p q⟩

end Crossing.Contact
end
