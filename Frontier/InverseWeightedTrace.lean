module

public import Frontier.DirectionalCost
public import Frontier.DirectionParts
public import Frontier.InverseLimit
public import Frontier.GradientSequence

@[expose] public section

/-! R53, local core step. A weighted inverse trace is bounded on any
target by the whole-space variation of the nonnegative scalar test. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)} {ψ f : Model.X n → ℝ}
    {U : Model.X n → Model.X n →L[ℝ] Model.X n} {C : ℝ≥0}

/-- Integration by parts on the whole space, without any support restriction
on the field, in the same trace normalization as inverseCost. -/
theorem trace_integral_by_parts {Z : Model.X n → Model.X n}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hz : ContDiff ℝ 1 Z) :
    (∫ y, f y * traceDiv Z y) = - ∫ y, fderiv ℝ f y (Z y) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let P (i) (y) := f y * inner ℝ (fderiv ℝ Z y (e i)) (e i)
  let Q (i) (y) := fderiv ℝ f y (e i) * inner ℝ (Z y) (e i)
  have hp (i : Fin n) : Integrable (P i) ∧ Integrable (Q i) ∧
      (∫ y, P i y) = - ∫ y, Q i y := by
    simpa only [P,Q,id_eq,fderiv_id,ContinuousLinearMap.id_apply,
      IntegrableOn,restrict_univ] using
      comp_directional_by_parts (E := univ) hf hc (by simp) contDiff_id hz (e i) (e i)
  have hP (y) : f y * traceDiv Z y = ∑ i, P i y := by
    rw [← divField_eq_traceDiv,Model.divField,Finset.mul_sum]
    simp [P,e,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
  have hQ (y) : fderiv ℝ f y (Z y) = ∑ i, Q i y := by
    calc
      _ = fderiv ℝ f y (∑ i, (e.repr (Z y)) i • e i) := by rw [e.sum_repr]
      _ = _ := by
        rw [_root_.map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [_root_.map_smul,OrthonormalBasis.repr_apply_apply,real_inner_comm, smul_eq_mul]
        exact mul_comm _ _
  simp only [hP,hQ]
  rw [integral_finsetSum _ (fun i _ => (hp i).1),
    integral_finsetSum _ (fun i _ => (hp i).2.1),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hp i).2.2

/-- Unit constant. Only the smooth field is tested on the whole space. -/
theorem smooth_inverse_weighted_trace {q : Model.X n → Model.X n}
    (hq : ContDiff ℝ 1 q) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun y => f y * inverseCost (q y) (fderiv ℝ q y)) ∧
    (∫ y, f y * inverseCost (q y) (fderiv ℝ q y)) ≤ ∫ y, ‖fderiv ℝ f y‖ := by
  have hz := normal_C1.comp hq
  have ht : Continuous (fun y => inverseCost (q y) (fderiv ℝ q y)) :=
    (inverseCost_continuous _).comp (hq.continuous.prodMk (hq.continuous_fderiv one_ne_zero))
  refine ⟨(hf.continuous.mul ht).integrable_of_hasCompactSupport hc.mul_right,?_⟩
  simp only [inverseCost_traceDiv hq]
  rw [trace_integral_by_parts hf hc hz]
  have hi := (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (μ := volume)
    (hc.fderiv ℝ)
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.norm
  exact Eventually.of_forall fun y => ((fderiv ℝ f y).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_normal_lt_one _).le)

/-- The target need not have interior, be bounded, have finite perimeter or
even be measurable. The only input on the test is C¹ compact support and
nonnegativity. No derivative of the singular part is required. -/
theorem inverse_weighted_trace (E : Set (Model.X n))
    (hg : ConvexOn ℝ univ ψ) (hl : LipschitzWith C ψ)
    (hu : ∀ᵐ y ∂volume, HessianAt ψ (U y) y)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    IntegrableOn (fun y => f y * inverseCost (gradient ψ y) (U y)) E ∧
    (∫ y in E, f y * inverseCost (gradient ψ y) (U y)) ≤ ∫ y, ‖fderiv ℝ f y‖ := by
  obtain ⟨u,hs⟩ := convex_gradient_sequence hg hl
  have hi i := smooth_inverse_weighted_trace (smooth_gradient_C1 (hs.1 i).1) hf hc
  have hp (i : ℕ) : 0 ≤ᵐ[volume] (fun y => f y *
      inverseCost (gradient (u i) y) (fderiv ℝ (gradient (u i)) y)) := by
    refine Eventually.of_forall fun y => mul_nonneg (hn y) ?_
    obtain ⟨ha,hb⟩ := smooth_gradient_psd (hs.1 i).1 (hs.1 i).2.1 y
    exact inverse_cost_positive ha (fun v => by rw [real_inner_comm]; exact hb v)
  obtain ⟨hj,hp',hb⟩ := integral_limit_le_of_nonneg
    (f := fun y => f y * inverseCost (gradient ψ y) (U y))
    (fun i => (hi i).1) hp (fun i => (hi i).2) (by
      filter_upwards [hu] with y hy
      have h := hs.2 y (U y) hy
      exact (((inverseCost_continuous _).tendsto _).comp (h.1.prodMk_nhds h.2)).const_mul _)
  exact ⟨hj.integrableOn,(setIntegral_le_integral hj hp').trans hb⟩

end Crossing.Contact
end
