module

public import Frontier.LocalGradient
public import Frontier.InverseLimit
public import Frontier.ApproxDefect

@[expose] public section

/-! Local perimeter tests keep the slack in the inverse inequality. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem uniform_normal_margin (n : ℕ) (hb : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Model.X n, ‖w‖ ≤ B → ‖normal w‖ + c ≤ 1 := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : Model.X n) B).exists_isMaxOn
    ⟨0,mem_closedBall_self hb⟩ normal_C1.continuous.norm.continuousOn
  refine ⟨1 - ‖normal z‖,sub_pos.mpr (norm_normal_lt_one _),fun w hw => ?_⟩
  have h : ‖normal w‖ ≤ ‖normal z‖ := hz (show w ∈ closedBall 0 B by simpa using hw)
  linarith

theorem traceDiv_continuous_C1 {Z : Model.X n → Model.X n} (hz : ContDiff ℝ 1 Z) :
    Continuous (traceDiv Z) := by
  let X := Model.X n
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact L.continuous.comp (hz.continuous_fderiv one_ne_zero)

theorem smooth_inverse_test_margin (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {q Z : Model.X n → Model.X n} (hq : ContDiff ℝ 1 q) {c : ℝ} (hc : 0 < c)
    (hqB : ∀ z ∈ D, ‖normal (q z)‖ + c ≤ 1) (hz : Model.test Z D) :
    (∫ x in E, inverseCost (q x) (fderiv ℝ q x)) + c * (∫ x in E, traceDiv Z x) ≤
      (Model.perimeter E).toReal := by
  have hw : ContDiff ℝ 1 (normal ∘ q) := normal_C1.comp hq
  have hsm : ContDiff ℝ 1 (c • Z) := hz.1.const_smul c
  have hb : ∀ z, ‖((normal ∘ q) + c • Z) z‖ ≤ 1 := by
    intro z
    rw [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    by_cases h : z ∈ D
    · apply (norm_add_le _ _).trans
      rw [norm_smul_of_nonneg hc.le]
      exact (add_le_add le_rfl (mul_le_of_le_one_right hc.le (hz.2.2.2 z))).trans (hqB z h)
    · have h0 : Z z = 0 := by
        by_contra hn
        exact h (hz.2.2.1 (subset_tsupport Z hn))
      rw [h0,smul_zero,add_zero]
      exact (norm_normal_lt_one _).le
  have h := integral_traceDiv_le_perimeter he hf (hw.add hsm) hb
  have hi {W : Model.X n → Model.X n} (hd : ContDiff ℝ 1 W) :
      IntegrableOn (traceDiv W) E volume :=
    ((traceDiv_continuous_C1 hd).continuousOn.integrableOn_compact
      he.isCompact_closure).mono_set subset_closure
  have heq : traceDiv ((normal ∘ q) + c • Z) =
      fun z => traceDiv (normal ∘ q) z + c * traceDiv Z z := by
    funext z
    unfold traceDiv
    rw [fderiv_add (hw.differentiable one_ne_zero z) (hsm.differentiable one_ne_zero z),
      fderiv_const_smul (hz.1.differentiable one_ne_zero z),
      ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,map_add,
      map_smul,smul_eq_mul]
  change (∫ x in E, traceDiv ((normal ∘ q) + c • Z) x) ≤ (Model.perimeter E).toReal at h
  rw [heq,integral_add (hi hw) ((hi hz.1).const_mul c),integral_const_mul] at h
  simpa only [inverseCost_traceDiv hq] using h


end Crossing.Contact
end
