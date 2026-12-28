import Frontier.DenseCycles
import Frontier.SlopeFullSupport

/-! Full source support and cyclic concentration imply a forward convex
gradient with the exact pushforward. The target needs no moment bound. -/
open Set MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
open scoped NNReal
noncomputable section
namespace Crossing.Cycles
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Set (X × X)}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem dense_fst_of_full_source {ν : Measure X} {π : Measure (X × X)}
    (h₁ : π.map Prod.fst = ν) (hν : ν.support = univ)
    (hπ : ∀ᵐ w ∂π, w ∈ Γ) : Dense (Prod.fst '' Γ) := by
  have hm : closure (Prod.fst '' Γ) ∈ ae ν := by
    rw [← h₁]
    apply (ae_map_iff measurable_fst.aemeasurable isClosed_closure.measurableSet).mpr
    exact hπ.mono fun w hw => subset_closure (mem_image_of_mem Prod.fst hw)
  intro x
  exact Measure.support_subset_of_isClosed isClosed_closure hm (hν.symm ▸ mem_univ x)

theorem forward_of_full_plan (μ : Measure X) [μ.IsAddHaarMeasure] {ν σ : Measure X}
    (ha : ν ≪ μ) (hν : ν.support = univ) {π : Measure (X × X)}
    (h₁ : π.map Prod.fst = ν) (h₂ : π.map Prod.snd = σ)
    (hcy : Cyclic Γ) (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    ∃ f : X → ℝ, ConvexOn ℝ univ f ∧
      (∀ w ∈ Γ, IsSubgradientOn f univ w.1 w.2) ∧
      (∀ᵐ w ∂π, gradient f w.1 = w.2) ∧ ν.map (gradient f) = σ := by
  obtain ⟨f, hc, hs⟩ := potential_of_dense (dense_fst_of_full_source h₁ hν hπ) hcy
  have hd := Crossing.Alex.differentiable_ac μ ha f hc
  rw [← h₁] at hd
  have hgraph : ∀ᵐ w ∂π, gradient f w.1 = w.2 := by
    filter_upwards [hπ, ae_of_ae_map measurable_fst.aemeasurable hd] with w hw h
    exact Crossing.Alex.gradient_eq_of_support h (hs _ hw)
  refine ⟨f, hc, hs, hgraph, ?_⟩
  rw [← h₁, Measure.map_map (Crossing.Alex.gradient_measurable f) measurable_fst]
  exact (Measure.map_congr hgraph).trans h₂

end Crossing.Cycles

namespace Crossing.Contact
open Crossing.Cycles Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

theorem interior_slope_forward_of_plan (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K)
    {σ : Measure (Model.X n)} {π : Measure (Model.X n × Model.X n)}
    {Γ : Set (Model.X n × Model.X n)}
    (h₁ : π.map Prod.fst = (volume.restrict K).map (slope (envelope K) u 0))
    (h₂ : π.map Prod.snd = σ)
    (hcy : Cyclic Γ) (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    ∃ f : Model.X n → ℝ, ConvexOn ℝ univ f ∧
      (∀ w ∈ Γ, IsSubgradientOn f univ w.1 w.2) ∧
      (∀ᵐ w ∂π, gradient f w.1 = w.2) ∧
      (volume.restrict K).map (gradient f ∘ slope (envelope K) u 0) = σ := by
  have hgeo := interior_slope_geometry hn hk hu hl
  obtain ⟨f,hf,hs,he,hpush⟩ := forward_of_full_plan volume hgeo.2.2.1
    (interior_slope_support_eq_univ hn hk hu hl hc) h₁ h₂ hcy hπ
  refine ⟨f,hf,hs,he,?_⟩
  rwa [AEMeasurable.map_map_of_aemeasurable (Crossing.Alex.gradient_measurable f).aemeasurable
    hgeo.2.1] at hpush

end Crossing.Contact
end
