module

public import Frontier.SlopeJet

@[expose] public section

/-! The weight for a compact slope test depends only on the two derivative
bounds, the slope radius and its normal margin. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

structure SlopeCut (χ : Model.X n → ℝ) (b s : ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  val : ∀ z, |χ z| ≤ 1
  deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ s
  supp : ∀ z, b < ‖z‖ → χ z = 0 ∧ fderiv ℝ χ z = 0

theorem slopeAction_bound (hc : SlopeCut χ b s) (hm : 0 ≤ M)
    (hP : ∀ a, ‖P a‖ ≤ M) (hP' : ∀ a, ‖fderiv ℝ P a‖ ≤ M)
    (hD : ‖D‖ ≤ (B : ℝ)) (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (he : ‖e‖ ≤ 1) :
    |inner ℝ (slopeAction χ P y z x D Q e) e| ≤
      ((B : ℝ) + s) * W b ^ 3 * M * inverseCost z Q + M := by
  have hs' := (norm_nonneg _).trans (hc.deriv z)
  have hw := (W_pos b).le
  have hq := inverse_cost_positive hs hu (q := z)
  by_cases hz : ‖z‖ ≤ b
  · have h' := slope_hessian_bound hs hu he hz
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) he).trans
    unfold slopeAction
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs]
    have ht : ‖(D (Q e), e)‖ ≤ (B : ℝ) * ‖Q e‖ + 1 := by
      rw [Prod.norm_def]
      exact max_le ((D.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one))) (he.trans (le_add_of_nonneg_left (by positivity)))
    have ha := (fderiv ℝ P (x,y)).le_opNorm (D (Q e),e)
    have hb := (fderiv ℝ χ z).le_opNorm (Q e)
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hc.val z)).trans
      (ha.trans (mul_le_mul (hP' _) ht (norm_nonneg _) hm)))
      (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right (hc.deriv _) (norm_nonneg _)))
        (hP _) (norm_nonneg _) (by positivity))).trans ?_
    calc
      _ = ((B : ℝ) + s) * M * ‖Q e‖ + M := by ring
      _ ≤ ((B : ℝ) + s) * M * (W b ^ 3 * inverseCost z Q) + M :=
        add_le_add (mul_le_mul_of_nonneg_left h' (by positivity)) le_rfl
      _ = _ := by ring
  · obtain ⟨h₀,h₁⟩ := hc.supp z (lt_of_not_ge hz)
    simp only [slopeAction,h₀,h₁,zero_apply,zero_smul,add_zero,
      inner_zero_left,abs_zero]
    positivity

theorem slopeDiv_bound (hc : SlopeCut χ b s) (hm : 0 ≤ M)
    (hP : ∀ a, ‖P a‖ ≤ M) (hP' : ∀ a, ‖fderiv ℝ P a‖ ≤ M)
    (hD : ‖D‖ ≤ (B : ℝ)) (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) :
    |slopeDiv χ P y z x D Q| ≤
      ((n : ℝ) * ((B : ℝ) + s) * W b ^ 3) * M * inverseCost z Q + (n : ℝ) * M := by
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    slopeAction_bound (x := x) (y := y) (z := z) hc hm hP hP' hD hs hu
      (e := v i) (v.norm_eq_one i).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Crossing.Contact
end
