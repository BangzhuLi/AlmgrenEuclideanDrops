module

public import Frontier.LiftedLip

@[expose] public section

/-! Directional estimates in the metric of the lifted normal. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_jet (q v : Model.X n) :
    ‖fderiv ℝ normal q v‖ + ‖fderiv ℝ reciprocalW q v‖ ≤
      2 * reciprocalW q * Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^ 2) := by
  let a := inner ℝ (normal q) v
  let t := reciprocalW q
  have ht : 0 < t := reciprocalW_pos q
  have hsq : ‖fderiv ℝ normal q v‖ ^ 2 + ‖fderiv ℝ reciprocalW q v‖ ^ 2 =
      t^2 * (‖v‖^2 - a^2) := by
    rw [(normal_deriv q).fderiv,(reciprocalW_deriv q).fderiv]
    change ‖t • Crossing.Jacobian.bend q v‖ ^ 2 + ‖(-(t^2)) * a‖ ^ 2 = _
    rw [norm_smul,Real.norm_of_nonneg ht.le,mul_pow,Real.norm_eq_abs,sq_abs,Crossing.Jacobian.bend_apply,
      norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
      real_inner_comm (normal q) v]
    have hh : t^2 + ‖normal q‖^2 = 1 := reciprocalW_sq q
    unfold a
    linarith only [congrArg (fun b => t^2 * (inner ℝ (normal q) v)^2 * b) hh]
  have hpos := nonneg_of_mul_nonneg_right
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq hsq) (sq_pos_of_pos ht)
  change _ ≤ 2*t*Real.sqrt (‖v‖^2 - a^2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hpos,mul_pow]
  nlinarith only [hsq,sq_nonneg ‖fderiv ℝ normal q v‖,sq_nonneg ‖fderiv ℝ reciprocalW q v‖,
    sq_nonneg (‖fderiv ℝ normal q v‖-‖fderiv ℝ reciprocalW q v‖)]

end Crossing.Contact
end
