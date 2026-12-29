module

public import Frontier.LayerRelative

@[expose] public section

/-! Absorb the square-root part of the spectral error pointwise against
the squared truncated distance. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


open Crossing.MetricOT
variable {B a j d h w : ℝ}

def layerPairConstant (A B C a : ℝ) :=
  B^2 * (C+2) + (B^2*C + 2*B*A*C) * (1+2*a)

theorem layer_relative_absorb (ha : 0 ≤ a) (hj : 0 ≤ j) (hd : d ∈ Icc (0:ℝ) 1) :
    d * relativeExcess (a*j) ≤ (1+2*a) * (d^2+j) := by
  unfold relativeExcess
  linarith only [sq_nonneg (d - Real.sqrt (a*j)),Real.sq_sqrt (mul_nonneg ha hj),
    mul_le_of_le_one_left (mul_nonneg ha hj) hd.2,hj,mul_nonneg ha (sq_nonneg d)]

theorem layer_flux_scalar (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hj : 0 ≤ j) (hd : d ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ B*d) (hh : |h| ≤ C + C * relativeExcess (a*j))
    (hw : |w| ≤ B*d + A*C*relativeExcess (a*j)) :
    |t^2*h + 2*t*w| ≤ layerPairConstant A B C a * (d^2+j) := by
  let e := relativeExcess (a*j)
  have he : 0 ≤ e := relativeExcess_nonneg (mul_nonneg ha hj)
  have ht' : |t^2| ≤ (B*d)^2 := by
    rw [abs_of_nonneg (sq_nonneg t),← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  have ht₁ : |2*t| ≤ 2*(B*d) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have h₁ := mul_le_mul ht' hh (abs_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul ht₁ hw (abs_nonneg _) ((abs_nonneg _).trans ht₁)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hd.1 hd.2) (show 0 ≤ B^2*C*e by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (layer_relative_absorb ha hj hd)
    (show 0 ≤ B^2*C + 2*B*A*C by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  unfold layerPairConstant
  unfold e at h₃
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ B^2*(C+2)*j by positivity]

end Crossing.Contact
end
