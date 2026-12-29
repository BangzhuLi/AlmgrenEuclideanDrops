module

public import Frontier.SlopeWeight

@[expose] public section

/-! Remove the artificial slope cut on each true inverse pair and compare
the regular density to the diagonal derivative with the existing root error. -/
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

theorem slopeAction_diagonal (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hp : ‖fderiv ℝ (displacementWeight V g) (x,y)‖ ≤ M) (hm : 0 ≤ M)
    (hc : x ∈ tsupport V → χ z = 1 ∧ fderiv ℝ χ z = 0)
    (he : ‖e‖ ≤ 1) (hd : x ∈ tsupport V → ‖D (Q e) - e‖ ≤ d) (hd' : 0 ≤ d) :
    |inner ℝ (slopeAction χ (displacementWeight V g) y z x D Q e) e -
      inner ℝ (fderiv ℝ (displacementWeight V g) (x,y) (e,e)) e| ≤ M * d := by
  by_cases hx : x ∈ tsupport V
  · obtain ⟨h₁,h₂⟩ := hc hx
    rw [slopeAction,h₁,h₂,zero_apply,zero_smul,add_zero,one_smul,
      ← inner_sub_left,← _root_.map_sub]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
      (((fderiv ℝ (displacementWeight V g) (x,y)).le_opNorm _).trans
        (mul_le_mul hp ?_ (norm_nonneg _) hm)))
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (hd hx) hd'
  have h₁ : V x = 0 := by
    by_contra h
    exact hx (subset_tsupport V h)
  have h₂ : fderiv ℝ V x = 0 := fderiv_of_notMem_tsupport ℝ hx
  simp only [slopeAction,displacementWeight_deriv hV hg,displacementWeight,h₁,h₂,zero_apply,
    smul_zero,add_zero,inner_zero_left,sub_zero,abs_zero]
  exact mul_nonneg hm hd'

theorem slopeDiv_diagonal (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hp : ‖fderiv ℝ (displacementWeight V g) (x,y)‖ ≤ M) (hm : 0 ≤ M)
    (hc : x ∈ tsupport V → χ z = 1 ∧ fderiv ℝ χ z = 0)
    (hd : x ∈ tsupport V → ∀ e, ‖e‖ ≤ 1 → ‖D (Q e) - e‖ ≤ d) (hd' : 0 ≤ d) :
    |slopeDiv χ (displacementWeight V g) y z x D Q - g (y-x) * Model.divField V x| ≤
      (n : ℝ) * M * d := by
  rw [← displacementWeight_diagonal hV hg]
  unfold slopeDiv
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    slopeAction_diagonal hV hg hp hm hc (v.norm_eq_one i).le
      (fun hx => hd hx (v i) (v.norm_eq_one i).le) hd')).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end Crossing.Contact
end
