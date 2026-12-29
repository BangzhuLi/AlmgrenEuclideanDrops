module

public import Frontier.InverseLimit
public import Frontier.DoubleTransport
public import Frontier.ForwardCost

@[expose] public section

/-! Pull the limiting inverse cost back by the actual transport, then use
the inverse derivative identity stored in Applied to cancel the two traces. -/
open MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.MetricOT Crossing.Alex LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]

theorem inverse_pull [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K E : Set X} {p : X → X} {φ Φ ψ : X → ℝ} {H U : X → X →L[ℝ] X} {C R L : ℝ≥0}
    (hk : MeasurableSet K) (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion μ K E p φ Φ ψ H U C R)
    (hi : IntegrableOn (fun y => inverseCost (gradient ψ y) (U y)) E μ) :
    IntegrableOn (fun x => inverseCost (p x) (U (gradient Φ (p x)))) K μ ∧
    (∫ x in K, inverseCost (p x) (U (gradient Φ (p x))) ∂μ) =
      ∫ y in E, inverseCost (gradient ψ y) (U y) ∂μ := by
  let g := fun y => inverseCost (gradient ψ y) (U y)
  have hm : AEMeasurable (gradient Φ ∘ p) (μ.restrict K) :=
    (gradient_measurable Φ).comp_aemeasurable (hp.continuousOn.aemeasurable hk)
  have h : Integrable g ((μ.restrict K).map (gradient Φ ∘ p)) := by
    rw [ht.push]
    exact hi
  have he : g ∘ (gradient Φ ∘ p) =ᵐ[μ.restrict K]
      (fun x => inverseCost (p x) (U (gradient Φ (p x)))) := by
    filter_upwards [ht.identities] with x hx
    simp only [g,Function.comp_apply,hx.1]
  refine ⟨((integrable_map_measure h.1 hm).mp h).congr he, ?_⟩
  refine (integral_congr_ae he.symm).trans ((integral_map hm h.1).symm.trans ?_)
  rw [ht.push]

omit [FiniteDimensional ℝ X] in
theorem stress_cancel {x : X} {Z : X → X} {f : X → ℝ} {s b : ℝ} {z : X}
    {H U G : X →L[ℝ] X}
    (ha : Applied G.toLinearMap H.toLinearMap U.toLinearMap (fderiv ℝ Z x).toLinearMap
      (fderiv ℝ normal z).toLinearMap b (f x) s) :
    traceDiv Z x ≤ inverseCost z U + (forwardWork Z f s x (H.comp G) - pairing Z id f s x) := by
  obtain ⟨_,⟨N,_,_,_,hdu,ht⟩,_⟩ := ha
  have h := (add_nonneg ht.inverse ht.forward).trans ht.combined
  simp only [loss,mul_sub,mul_one,map_sub,← hdu] at h
  unfold inverseCost forwardWork pairing
  rw [fderiv_id]
  change traceDiv Z x ≤ _ +
    (LinearMap.trace ℝ X (stressTensor Z f s x * (H.toLinearMap * G.toLinearMap)) -
      LinearMap.trace ℝ X (stressTensor Z f s x * 1))
  rw [mul_one]
  unfold stressTensor traceDiv
  linarith only [h]

end Crossing.Contact
end
