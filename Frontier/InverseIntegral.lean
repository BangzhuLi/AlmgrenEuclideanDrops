module

public import Frontier.PerimeterSurface
public import Frontier.InverseTest

@[expose] public section

open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
theorem normal_C1 : ContDiff ℝ 1 (normal (X := X)) := by
  have h : ContDiff ℝ 1 (W (X := X)) :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun x => by dsimp; positivity)
  exact (h.inv (fun x => (W_pos x).ne')).smul contDiff_id

/-- The inverse integrand, defined on a gradient and an independent Hessian. -/
def inverseCost (z : X) (U : X →L[ℝ] X) : ℝ :=
  LinearMap.trace ℝ X ((fderiv ℝ normal z).toLinearMap * U.toLinearMap)

theorem inverseCost_continuous (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] :
    Continuous (fun t : X × (X →L[ℝ] X) => inverseCost t.1 t.2) := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact T.continuous.comp
    (((normal_C1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_comp continuous_snd)

omit [FiniteDimensional ℝ X] in
theorem inverseCost_traceDiv {q : X → X} (hq : ContDiff ℝ 1 q) (x : X) :
    inverseCost (q x) (fderiv ℝ q x) = traceDiv (normal ∘ q) x := by
  unfold inverseCost traceDiv
  rw [fderiv_comp x (normal_deriv _).differentiableAt (hq.differentiable one_ne_zero _)]
  rfl

variable {n : ℕ} {E : Set (Model.X n)}

/-- A single inverse test. The competitor is only assumed bounded and of
finite perimeter. Its boundary need not be regular. -/
theorem inverse_test_integral (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {q : Model.X n → Model.X n} (hq : ContDiff ℝ 1 q)
    (hs : ∀ᵐ y ∂volume.restrict E, (fderiv ℝ q y).toLinearMap.IsSymmetric ∧
      ∀ v, 0 ≤ inner ℝ (fderiv ℝ q y v) v) :
    IntegrableOn (fun y => inverseCost (q y) (fderiv ℝ q y)) E volume ∧
    (∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (q y) (fderiv ℝ q y)) ∧
    (∫ y in E, inverseCost (q y) (fderiv ℝ q y)) ≤ (Model.perimeter E).toReal := by
  have hc : Continuous (fun y => inverseCost (q y) (fderiv ℝ q y)) :=
    (inverseCost_continuous _).comp (hq.continuous.prodMk (hq.continuous_fderiv one_ne_zero))
  refine ⟨(hc.continuousOn.integrableOn_compact he.isCompact_closure).mono_set subset_closure,?_,?_⟩
  · filter_upwards [hs] with y hy
    rw [inverseCost_traceDiv hq]
    have hw : gradient (W (X := Model.X n)) = normal := funext fun z => (W_gradient z).gradient
    have hh := inverse_test (hq.differentiable one_ne_zero y).hasFDerivAt hy.1 hy.2
    rw [hw] at hh
    exact hh.2.2
  · simp only [inverseCost_traceDiv hq]
    exact integral_traceDiv_le_perimeter he hf (normal_C1.comp hq) (fun x => (norm_normal_lt_one _).le)

end Crossing.Contact
end
