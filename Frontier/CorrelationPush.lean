module

public import Frontier.DotExhaustion

@[expose] public section

/-! Transfer of a correlation maximizer along an injective source field
with a measurable left inverse on the source distribution. -/
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
namespace Crossing.OT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {π ρ : Measure (X × X)} {p r : X → X}

def liftFirst (p : X → X) (z : X × X) := (p z.1,z.2)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem liftFirst_maps (π : Measure (X × X)) (hp : Measurable p) :
    Measurable (liftFirst p) ∧
    (π.map (liftFirst p)).map Prod.fst = (π.map Prod.fst).map p ∧
    (π.map (liftFirst p)).map Prod.snd = π.map Prod.snd := by
  have h : Measurable (liftFirst p) := (hp.comp measurable_fst).prodMk measurable_snd
  refine ⟨h,?_,?_⟩
  · rw [Measure.map_map measurable_fst h,Measure.map_map hp measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd h]
    rfl

theorem liftFirst_return (π ρ : Measure (X × X)) (hp : Measurable p) (hr : Measurable r)
    (hl : ∀ᵐ x ∂π.map Prod.fst, r (p x) = x)
    (h₁ : ρ.map Prod.fst = (π.map Prod.fst).map p) (h₂ : ρ.map Prod.snd = π.map Prod.snd) :
    (ρ.map (liftFirst r)).map Prod.fst = π.map Prod.fst ∧
    (ρ.map (liftFirst r)).map Prod.snd = π.map Prod.snd ∧
    (ρ.map (liftFirst r)).map (liftFirst p) = ρ := by
  have ha := liftFirst_maps ρ hr
  have hb := liftFirst_maps (ρ.map (liftFirst r)) hp
  refine ⟨?_,ha.2.2.trans h₂,?_⟩
  · rw [ha.2.1,h₁,Measure.map_map hr hp]
    exact (Measure.map_congr (show r ∘ p =ᵐ[π.map Prod.fst] id from hl)).trans Measure.map_id
  rw [Measure.map_map hb.1 ha.1]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  have hv : ∀ᵐ x ∂ρ.map Prod.fst, p (r x) = x := by
    rw [h₁]
    refine (ae_map_iff hp.aemeasurable
      (measurableSet_eq_fun (hp.comp hr) measurable_id)).mpr ?_
    exact hl.mono fun _ h => congrArg p h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hv] with z hz
  exact Prod.ext hz rfl

theorem dotOptimal_of_lift (hp : Measurable p) (hr : Measurable r)
    (hl : ∀ᵐ x ∂π.map Prod.fst, r (p x) = x)
    (hi : Integrable (fun z => inner ℝ (p z.1) z.2) π)
    (hmax : ∀ ρ : Measure (X × X), ρ.map Prod.fst = π.map Prod.fst →
      ρ.map Prod.snd = π.map Prod.snd →
      (∫ z, inner ℝ (p z.1) z.2 ∂ρ) ≤ ∫ z, inner ℝ (p z.1) z.2 ∂π) :
    DotOptimal (π.map (liftFirst p)) := by
  have hm : Measurable (dotCost : X × X → ℝ) :=
    (continuous_fst.inner continuous_snd).measurable
  have ha := liftFirst_maps π hp
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable ha.1.aemeasurable).mpr hi,?_⟩
  intro ρ hx hy _
  obtain ⟨hx',hy',heq⟩ := liftFirst_return π ρ hp hr hl (hx.trans ha.2.1) (hy.trans ha.2.2)
  rw [← heq,integral_map ha.1.aemeasurable hm.aestronglyMeasurable,
    integral_map ha.1.aemeasurable hm.aestronglyMeasurable]
  exact hmax _ hx' hy'

end Crossing.OT
end
