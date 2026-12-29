module

public import Frontier.PathExchange
public import Frontier.Normalize
public import Frontier.Score
public import LiMath.Measure.Plans
public import Frontier.Pair

@[expose] public section

/-! Cyclically monotone plans and bounded convex gradients from marginal data. -/
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
open LiMath.Measure.Plans

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {C R : ℝ≥0} {ν σ : Measure X}

/-- No density assumptions are necessary for the existence of a cyclic plan. -/
theorem probability_cyclic (ν σ : Measure X) (hν : IsProbabilityMeasure ν)
    (hσ : IsProbabilityMeasure σ) (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C)
    (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R) : CyclicPlan ν σ R := by
  obtain ⟨f, hf, hb, heq⟩ := exists_score (X := X) C R
  obtain ⟨π, hπ, h₁, h₂, hopt⟩ := exists_max_plan_bounded ν σ hf hb
  let Γ := π.support ∩ ({x : X | ‖x‖ ≤ C} ×ˢ {y : X | ‖y‖ ≤ R})
  have hfull : ∀ᵐ z ∂π, z ∈ Γ := by
    have hsup : ∀ᵐ z ∂π, z ∈ π.support := Measure.support_mem_ae
    exact hsup.and (plan_ae_mem (K := {x : X | ‖x‖ ≤ C}) (E := {y : X | ‖y‖ ≤ R})
      hc hr h₁ h₂)
  refine ⟨π, Γ, h₁, h₂, hfull.exists, ?_, fun _ hz => hz.2.2, hfull⟩
  refine support_cyclic (π := π) hf hb ?_ inter_subset_left
    (fun a b => heq _ _ b.property.2.1 a.property.2.2)
  intro ρ hp hx hy
  exact hopt ρ hp (hx.trans h₁) (hy.trans h₂)

theorem finite_cyclic [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hm : ν univ = σ univ) (hn : ν univ ≠ 0)
    (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R) :
    CyclicPlan ν σ R :=
  cyclicPlan_of_probability hm hn hc hr probability_cyclic

/-- A bounded convex-gradient transport with two inverse representatives
for any two bounded, absolutely continuous finite marginals of equal
positive mass. No coupling, regularity of potentials or inverse is input. -/
theorem bounded_gradients (μ : Measure X) [μ.IsAddHaarMeasure]
    [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hm : ν univ = σ univ) (hn : ν univ ≠ 0)
    (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (ha : ν ≪ μ) (hb : σ ≪ μ) :
    ∃ Φ ψ : X → ℝ, ConvexOn ℝ univ Φ ∧ LipschitzWith R Φ ∧
      ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ ∧
      ν.map (gradient Φ) = σ ∧ σ.map (gradient ψ) = ν ∧
      (∀ᵐ x ∂ν, gradient ψ (gradient Φ x) = x) ∧
      (∀ᵐ y ∂σ, gradient Φ (gradient ψ y) = y) := by
  obtain ⟨π, Γ, h₁, h₂, hne, hcy, hR, hπ⟩ := finite_cyclic hm hn hc hr
  obtain ⟨f, hf, _, _, hpush⟩ :=
    Cycles.forward_of_plan μ ha h₁ h₂ hne hcy hR hπ
  obtain ⟨Φ, ψ, hΦ, hL, hψ, hL', _, ht⟩ :=
    Alex.pair_of_push (P := {t : X | ‖t‖ ≤ C}) (E := {t : X | ‖t‖ ≤ R})
      ⟨0, by simp⟩ (fun _ h => h) hc (fun _ h => h) hr
      (Alex.differentiable_ac μ ha) (Alex.differentiable_ac μ hb) hf hpush
  exact ⟨Φ, ψ, hΦ, hL, hψ, hL', ht⟩

end Crossing.OT
