module

public import Frontier.CollarJetBound

@[expose] public section

/-! Transfer of the weighted tangent norm across the support of a
unit-scale convolution kernel. All slopes, including zero, are allowed. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {q p x y z v e : Model.X n}
  {A C r : ℝ} {s k : Model.X n → ℝ} {L : ℝ≥0}


def layerWeight (q v : Model.X n) := reciprocalW q ^ 2 *
  Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)

theorem layerWeight_nonneg (q v : Model.X n) : 0 ≤ layerWeight q v := by
  unfold layerWeight
  positivity

def layerGram (q v : Model.X n) := ‖q‖^2 * ‖v‖^2 - inner ℝ q v ^ 2

theorem layerGram_nonneg (q v : Model.X n) : 0 ≤ layerGram q v := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q v) 2
  rw [sq_abs,mul_pow] at h
  exact sub_nonneg.mpr h

theorem layerGram_triangle (p v z : Model.X n) :
    layerGram (p+z) v ≤ 2*layerGram p v + 2*layerGram z v := by
  have h := layerGram_nonneg (p-z) v
  unfold layerGram at *
  rw [norm_sub_sq_real,inner_sub_left] at h
  rw [norm_add_sq_real,inner_add_left]
  linarith only [h]

theorem layerWeight_square (q v : Model.X n) :
    layerWeight q v ^ 2 = reciprocalW q ^ 6 * (‖v‖^2 + layerGram q v) := by
  have hl := (abs_real_inner_le_norm (normal q) v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_normal_lt_one _).le)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hh
  rw [layerWeight,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hh),normal,real_inner_smul_left,
    reciprocalW,layerGram]
  have hw := W_pos q
  field_simp
  linarith only [congrArg (fun t => t * ‖v‖^2) (W_sq q)]

theorem reciprocalW_local (h : ‖p-q‖ ≤ 1) : reciprocalW q ≤ 2 * reciprocalW p := by
  have hl := (collar_W_lip n).dist_le_mul p q
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at hl
  have hp := W_pos p
  have hq := W_pos q
  rw [reciprocalW,reciprocalW]
  field_simp
  linarith only [(abs_le.mp hl).2,h,collar_W_one q]

theorem layerWeight_local (h : ‖p-q‖ ≤ 1) (v : Model.X n) :
    layerWeight q v ≤ 16 * layerWeight p v := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [one_pow,norm_sub_rev] at hu
  have ht := layerGram_triangle p v (q-p)
  rw [show p+(q-p)=q by abel] at ht
  have hz : layerGram (q-p) v ≤ ‖v‖^2 := (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_of_le_one_left (sq_nonneg _) hu)
  have h₁ : ‖v‖^2 + layerGram q v ≤ 4 * (‖v‖^2 + layerGram p v) := by
    linarith only [hz,ht,sq_nonneg ‖v‖,layerGram_nonneg p v]
  have h₂ := pow_le_pow_left₀ (reciprocalW_pos q).le (reciprocalW_local h) 6
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (layerWeight_nonneg _ _))
  rw [layerWeight_square,mul_pow,layerWeight_square]
  refine (mul_le_mul h₂ h₁ (add_nonneg (sq_nonneg _) (layerGram_nonneg q v))
    (by positivity)).trans_eq ?_
  ring

end Crossing.Contact
end
