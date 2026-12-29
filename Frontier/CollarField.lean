module

public import Frontier.CollarRadius

@[expose] public section

/-! The radial collar field in slope coordinates and its exact derivative. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def reciprocalW (z : Model.X n) := (W z)⁻¹

def collarField (z : Model.X n) := (-(reciprocalW z)^3) • z

theorem reciprocalW_pos (z : Model.X n) : 0 < reciprocalW z := inv_pos.mpr (W_pos _)
theorem reciprocalW_le_one (z : Model.X n) : reciprocalW z ≤ 1 :=
  inv_le_one_of_one_le₀ (collar_W_one z)

theorem reciprocalW_C1 (n : ℕ) : ContDiff ℝ 1 (reciprocalW (n := n)) := by
  have h : ContDiff ℝ 1 (W (X := Model.X n)) :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun x => by dsimp; positivity)
  exact h.inv (fun x => (W_pos x).ne')

theorem reciprocalW_deriv (z : Model.X n) :
    HasFDerivAt reciprocalW ((-reciprocalW z ^ 2) • (innerSL ℝ (normal z))) z := by
  have h : HasFDerivAt W (innerSL ℝ (normal z)) z := (W_gradient z).hasFDerivAt
  unfold reciprocalW
  rw [inv_pow]
  exact (hasDerivAt_inv (W_pos z).ne').comp_hasFDerivAt z h

theorem collarField_C1 (n : ℕ) : ContDiff ℝ 1 (collarField (n := n)) :=
  ((reciprocalW_C1 n).pow 3).neg.smul contDiff_id

theorem collarField_normal (z : Model.X n) :
    collarField z = (-reciprocalW z ^ 2) • normal z := by
  rw [collarField,normal,smul_smul,neg_mul,reciprocalW,pow_succ]

theorem reciprocalW_sq (z : Model.X n) :
    reciprocalW z ^ 2 + ‖normal z‖^2 = 1 := by
  rw [normal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (W_pos _).le),
    reciprocalW,mul_pow,← mul_one_add,← W_sq,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (W_pos _).ne')]

theorem collarField_bound (z : Model.X n) :
    ‖collarField z‖ ≤ reciprocalW z ^ 2 ∧ reciprocalW z ^ 2 ≤ 2 * (1 - ‖normal z‖) := by
  rw [collarField_normal,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
  exact ⟨mul_le_of_le_one_right (sq_nonneg _) (norm_normal_lt_one _).le,
    by nlinarith only [reciprocalW_sq z,sq_nonneg (1-‖normal z‖)]⟩

theorem collarField_deriv (z e : Model.X n) :
    fderiv ℝ collarField z e =
      (reciprocalW z)^3 • ((3 * inner ℝ (normal z) e) • normal z - e) := by
  have h := ((hasDerivAt_pow 3 (reciprocalW z)).comp_hasFDerivAt z (reciprocalW_deriv z)).neg
  have h' := (h.smul (hasFDerivAt_id (𝕜 := ℝ) z)).fderiv
  change fderiv ℝ collarField z = _ at h'
  rw [h']
  change (-(reciprocalW z)^3) • e +
    (-(↑(3:ℕ) * reciprocalW z ^ (3-1) * (-(reciprocalW z)^2 * inner ℝ (normal z) e))) • z = _
  rw [smul_sub,neg_smul,add_comm,← sub_eq_add_neg]
  congr 1
  rw [smul_smul,normal,smul_smul]
  congr 1
  unfold reciprocalW
  norm_num
  ring

end Crossing.Contact
end
