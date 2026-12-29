module

public import Frontier.CollarField

@[expose] public section

/-! A regularization-independent derivative bound for the inverse
q ↦ S(q)/W(q) when S has linear growth and bounded derivative. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def collarInverseD (z x : Model.X n) (D : Model.X n →L[ℝ] Model.X n) :=
  reciprocalW z • D +
    ((-reciprocalW z ^ 2) • (innerSL ℝ (normal z))).smulRight x

def collarInverseValue (z x : Model.X n) := reciprocalW z • x

theorem collarInverseD_apply (z x : Model.X n) (D : Model.X n →L[ℝ] Model.X n)
    (e : Model.X n) :
    collarInverseD z x D e = reciprocalW z • (D e -
      inner ℝ (normal z) e • collarInverseValue z x) := by
  change reciprocalW z • D e + (-reciprocalW z ^ 2 * inner ℝ (normal z) e) • x = _
  rw [collarInverseValue,smul_sub,smul_smul,smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
  congr 3
  ring

theorem collarInverse_deriv (h : DifferentiableAt ℝ S z) :
    HasFDerivAt (fun v => collarInverseValue v (S v))
      (collarInverseD z (S z) (fderiv ℝ S z)) z :=
  (reciprocalW_deriv z).smul h.hasFDerivAt

theorem collarInverseD_bound (hd : ‖D‖ ≤ (B:ℝ)) (hx : ‖x‖ ≤ M * W z) (e : Model.X n) :
    ‖collarInverseD z x D e‖ ≤ reciprocalW z * (B + M) * ‖e‖ := by
  have hz := W_pos z
  have h : ‖collarInverseValue z x‖ ≤ M := by
    rw [collarInverseValue,norm_smul,Real.norm_of_nonneg (reciprocalW_pos z).le,
      reciprocalW,inv_mul_le_iff₀ hz,mul_comm]
    exact hx
  rw [collarInverseD_apply,norm_smul,Real.norm_of_nonneg (reciprocalW_pos _).le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (reciprocalW_pos _).le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,add_mul,mul_comm M]
  exact add_le_add ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    (mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_normal_lt_one _).le))
      h (norm_nonneg _) (norm_nonneg _))

end Crossing.Contact
end
