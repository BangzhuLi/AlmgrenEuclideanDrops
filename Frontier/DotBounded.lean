module

public import Frontier.CorrelationBlocks

@[expose] public section

/-! Local determinism of plans maximizing correlation, in both directions. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
open Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure (X × X)} {C R : ℝ≥0}

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
private theorem dot_sq_integrable {μ : Measure X} [IsFiniteMeasure μ]
    (hc : ∀ᵐ x ∂μ, ‖x‖ ≤ C) : Integrable (fun x => ‖x‖^2) μ := by
  refine (integrable_const ((C:ℝ)^2)).mono'
    (continuous_norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [hc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem DotOptimal.bounded_graphs [IsFiniteMeasure π] (h : DotOptimal π)
    (μ : Measure X) [μ.IsAddHaarMeasure]
    (h₁ : π.map Prod.fst ≪ μ) (h₂ : π.map Prod.snd ≪ μ)
    (hc : ∀ᵐ x ∂π.map Prod.fst, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂π.map Prod.snd, ‖y‖ ≤ R) :
    ∃ T S : X → X, Measurable T ∧ Measurable S ∧
      ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  by_cases h0 : π = 0
  · exact ⟨id,id,measurable_id,measurable_id,by simp [h0]⟩
  have hm : (π.map Prod.fst) univ = (π.map Prod.snd) univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ]
    rfl
  have hn : (π.map Prod.fst) univ ≠ 0 := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
    exact Measure.measure_univ_ne_zero.mpr h0
  obtain ⟨Φ,ψ,_,_,_,_,_,_,hinv,_,hQ,_⟩ := bounded_optimal μ hm hn hc hr h₁ h₂
  let T := gradient Φ
  let S := gradient ψ
  have hT : Measurable T := gradient_measurable Φ
  have hS : Measurable S := gradient_measurable ψ
  let ρ := graphPlan (π.map Prod.fst) T
  have e₁ : ρ.map Prod.fst = π.map Prod.fst := hQ.first
  have e₂ : ρ.map Prod.snd = π.map Prod.snd := hQ.second
  have hA := dot_sq_integrable hc
  have hB := dot_sq_integrable hr
  have hcost := hQ.compare π rfl rfl
  have hi := dot_quadratic_identity hA hB hcost.1
  have hj := dot_quadratic_identity (π := ρ) (e₁.symm ▸ hA) (e₂.symm ▸ hB) hQ.finite_cost
  have hmax := h.2 ρ e₁ e₂ hj.1
  have hj' := hj.2
  rw [e₁,e₂] at hj'
  have heq : π = ρ := hcost.2.2 (by
    change (∫ z, quadratic z ∂π) ≤ ∫ z, quadratic z ∂ρ
    linarith only [hi.2,hj',hmax])
  refine ⟨T,S,hT,hS,?_⟩
  rw [heq]
  have hm' : Measurable (fun x => (x,T x)) := measurable_id.prodMk hT
  refine (ae_map_iff hm'.aemeasurable
    ((measurableSet_eq_fun (hT.comp measurable_fst) measurable_snd).inter
      (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst))).mpr ?_
  exact hinv.mono fun _ hz => ⟨rfl,hz⟩

end Crossing.OT
end
