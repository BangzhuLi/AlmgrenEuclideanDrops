module

public import Frontier.SlopeControl

@[expose] public section

/-! A product test for the difference variable. Along diagonal directions
the derivative on the weight cancels exactly. -/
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

def displacementWeight (V : Model.X n → Model.X n) (g : Model.X n → ℝ)
    (a : Model.X n × Model.X n) := g (a.2 - a.1) • V a.1

theorem displacementWeight_C1 (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (displacementWeight V g) :=
  (hg.comp (contDiff_snd.sub contDiff_fst)).smul (hV.comp contDiff_fst)

theorem displacementWeight_deriv (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (a w : Model.X n × Model.X n) :
    fderiv ℝ (displacementWeight V g) a w =
      g (a.2 - a.1) • fderiv ℝ V a.1 w.1 +
      fderiv ℝ g (a.2 - a.1) (w.2 - w.1) • V a.1 := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ _ _) a := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ _ _) a := hasFDerivAt_snd
  have ha := (hg.differentiable one_ne_zero (a.2-a.1)).hasFDerivAt.comp a
    (f := fun z => z.2 - z.1) (hy.sub hx)
  have hb := (hV.differentiable one_ne_zero a.1).hasFDerivAt.comp a hx
  have hh := (ha.smul hb).fderiv
  change fderiv ℝ (displacementWeight V g) a = _ at hh
  rw [hh]
  rfl

theorem displacementWeight_bound (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hm : 0 ≤ M) (hv : ∀ x, ‖V x‖ ≤ M) (hv' : ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    (hB : ∀ z, ‖g z‖ ≤ b) (hB' : ∀ z, ‖fderiv ℝ g z‖ ≤ b) :
    (∀ a, ‖displacementWeight V g a‖ ≤ 3 * M * b) ∧
    (∀ a, ‖fderiv ℝ (displacementWeight V g) a‖ ≤ 3 * M * b) := by
  have hb := (norm_nonneg _).trans (hB 0)
  constructor
  · intro a
    rw [displacementWeight,norm_smul]
    exact (mul_le_mul (hB _) (hv _) (norm_nonneg _) hb).trans
      (by nlinarith only [mul_nonneg hm hb])
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [displacementWeight_deriv hV hg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have hx : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hz := (norm_sub_le w.2 w.1).trans (add_le_add hy hx)
  refine (add_le_add (mul_le_mul (hB _) (((fderiv ℝ V _).le_opNorm _).trans
    (mul_le_mul (hv' _) hx (norm_nonneg _) hm)) (norm_nonneg _) hb)
    (mul_le_mul (((fderiv ℝ g _).le_opNorm _).trans
      (mul_le_mul (hB' _) hz (norm_nonneg _) hb)) (hv _) (norm_nonneg _)
        (by positivity))).trans_eq ?_
  ring

theorem displacementWeight_diagonal (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (x y : Model.X n) :
    let v := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ i : Fin n, inner ℝ (fderiv ℝ (displacementWeight V g) (x,y) (v i,v i)) (v i)) =
      g (y - x) * Model.divField V x := by
  simp [Model.divField,Finset.mul_sum,EuclideanSpace.basisFun_apply,
    displacementWeight_deriv hV hg,EuclideanSpace.inner_single_right]

end Crossing.Contact
end
