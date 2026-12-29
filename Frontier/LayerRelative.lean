module

public import Frontier.LayerBudgetDensity
public import Frontier.CollarSpectrum

@[expose] public section

/-! Two simultaneous rank-one tests against tG ± (U-G) transfer the
compensated derivative bound to the noncommuting paired Hessians. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


variable {G : Model.X n →L[ℝ] Model.X n}

theorem layer_budget_relative (hG : G.toLinearMap.IsSymmetric)
    (hU : U.toLinearMap.IsSymmetric) (hA : 0 ≤ A)
    (hD : ∀ v, |D v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (h : ∀ v, |inner ℝ (U v) v - inner ℝ (G v) v| ≤ t * inner ℝ (G v) v) :
    |inverseCost q U - inverseCost q G| ≤ t * inverseCost q G ∧
      |D (U (normal q)) - D (G (normal q))| ≤ A * (t * inverseCost q G) := by
  let P := t • G + (U-G)
  let N := t • G - (U-G)
  have sp : P.toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (t • G v + (U v - G v)) w = inner ℝ v (t • G w + (U w - G w))
    rw [inner_add_left,inner_sub_left,real_inner_smul_left,inner_add_right,inner_sub_right,
      real_inner_smul_right]
    rw [show inner ℝ (G v) w = inner ℝ v (G w) from hG v w,
      show inner ℝ (U v) w = inner ℝ v (U w) from hU v w]
  have sn : N.toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (t • G v - (U v - G v)) w = inner ℝ v (t • G w - (U w - G w))
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_smul_right]
    rw [show inner ℝ (G v) w = inner ℝ v (G w) from hG v w,
      show inner ℝ (U v) w = inner ℝ v (U w) from hU v w]
  have hp (v) : 0 ≤ inner ℝ (P v) v := by
    change 0 ≤ inner ℝ (t • G v + (U v - G v)) v
    rw [inner_add_left,inner_sub_left,real_inner_smul_left]
    linarith only [(abs_le.mp (h v)).1]
  have hn (v) : 0 ≤ inner ℝ (N v) v := by
    change 0 ≤ inner ℝ (t • G v - (U v - G v)) v
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
    exact sub_nonneg.mpr (abs_le.mp (h v)).2
  have cp : inverseCost q P = t * inverseCost q G + (inverseCost q U - inverseCost q G) := by
    unfold inverseCost P
    rw [ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul,mul_add,mul_sub,mul_smul_comm,map_add,map_smul,
      map_sub,smul_eq_mul]
  have cn : inverseCost q N = t * inverseCost q G - (inverseCost q U - inverseCost q G) := by
    unfold inverseCost N
    rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul,mul_sub,mul_sub,mul_smul_comm,map_sub,map_smul,
      map_sub,smul_eq_mul]
  constructor
  · have h₁ := inverse_cost_positive (q := q) sp hp
    have h₂ := inverse_cost_positive (q := q) sn hn
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,cp,cn]
  · have h₁ := layer_budget_derivative sp hp hA hD
    have h₂ := layer_budget_derivative sn hn hA hD
    unfold P at h₁
    unfold P at cp
    unfold N at h₂
    unfold N at cn
    rw [cp,add_apply,sub_apply,
      smul_apply,map_add,map_sub,map_smul,smul_eq_mul,abs_le] at h₁
    rw [cn,sub_apply,sub_apply,
      smul_apply,map_sub,map_sub,map_smul,smul_eq_mul,abs_le] at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Crossing.Contact
end
