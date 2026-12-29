module

public import Frontier.SlopeFatou
public import Frontier.InverseMargin

@[expose] public section

/-! The bounded-target, zero-boundary-weight compensated passage rule.
No assumption that the test field is supported inside the target. -/

open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

private theorem slope_test_sign (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hq : ContDiff ℝ 1 q) (hv : ContDiff ℝ 1 V) (hc : 0 < C)
    (hb : ∀ y, ‖V y‖ ≤ C * (1 - ‖normal (q y)‖)) {c : ℝ} (hs : |c| = C⁻¹) :
    (∫ y in E, inverseCost (q y) (fderiv ℝ q y)) + c * (∫ y in E, traceDiv V y) ≤
      (Model.perimeter E).toReal := by
  have hw : ContDiff ℝ 1 (normal ∘ q) := normal_C1.comp hq
  have hsm : ContDiff ℝ 1 (c • V) := hv.const_smul c
  have htest : ∀ y, ‖((normal ∘ q) + c • V) y‖ ≤ 1 := by
    intro y
    rw [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,hs]
    have h := (inv_mul_le_iff₀ hc).mpr (hb y)
    linarith only [h]
  have h := integral_traceDiv_le_perimeter he hf (hw.add hsm) htest
  have hi {W : Model.X n → Model.X n} (hd : ContDiff ℝ 1 W) :
      IntegrableOn (traceDiv W) E volume :=
    ((traceDiv_continuous_C1 hd).continuousOn.integrableOn_compact
      he.isCompact_closure).mono_set subset_closure
  have heq : traceDiv ((normal ∘ q) + c • V) =
      fun z => traceDiv (normal ∘ q) z + c * traceDiv V z := by
    funext z
    unfold traceDiv
    rw [fderiv_add (hw.differentiable one_ne_zero z) (hsm.differentiable one_ne_zero z),
      fderiv_const_smul (hv.differentiable one_ne_zero z),
      ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,map_add,
      map_smul,smul_eq_mul]
  change (∫ x in E, traceDiv ((normal ∘ q) + c • V) x) ≤ (Model.perimeter E).toReal at h
  rw [heq,integral_add (hi hw) ((hi hv).const_mul c),integral_const_mul] at h
  simpa only [inverseCost_traceDiv hq] using h

theorem slope_test_pair (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hq : ContDiff ℝ 1 q) (hv : ContDiff ℝ 1 V) (hc : 0 < C)
    (hb : ∀ y, ‖V y‖ ≤ C * (1 - ‖normal (q y)‖))
    (hd : ∀ y, |traceDiv V y| ≤ C * inverseCost (q y) (fderiv ℝ q y) + A) :
    CompensatedPair (volume.restrict E) (Model.perimeter E).toReal C A
      (fun y => inverseCost (q y) (fderiv ℝ q y)) (traceDiv V) := by
  have hi {W : Model.X n → Model.X n} (hW : ContDiff ℝ 1 W) :
      IntegrableOn (traceDiv W) E volume :=
    ((traceDiv_continuous_C1 hW).continuousOn.integrableOn_compact
      he.isCompact_closure).mono_set subset_closure
  refine ⟨?_,hi hv,Eventually.of_forall hd,?_⟩
  · simp only [inverseCost_traceDiv hq]
    exact hi (normal_C1.comp hq)
  have h₁ := slope_test_sign he hf hq hv hc hb (c := C⁻¹) (abs_of_pos (inv_pos.mpr hc))
  have h₂ := slope_test_sign he hf hq hv hc hb (c := -C⁻¹) (by rw [abs_neg,abs_of_pos (inv_pos.mpr hc)])
  rw [abs_le,neg_le,← inv_mul_le_iff₀ hc,← inv_mul_le_iff₀ hc]
  constructor <;> linarith only [h₁,h₂]

end Crossing.Contact
end
