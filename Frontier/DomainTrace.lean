import Frontier.OpenTrace

/-! Equality of measures on a whole open domain follows from all compact
charts, for arbitrary mass at infinity. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem open_chart_equality {ν : Measure (Model.X n)} (ho : IsOpen S)
    (he : ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ S →
      μ.restrict V = ν.restrict V) :
    μ.restrict S = ν.restrict S := by
  obtain ⟨W,hw,h⟩ := open_chart_cover ho
  have hm := MeasurableSet.disjointed (fun i => (h i).1.measurableSet)
  have hW : (⋃ i, disjointed W i) = S := iUnion_disjointed.trans hw
  rw [← hW,Measure.restrict_iUnion (disjoint_disjointed W) hm,
    Measure.restrict_iUnion (disjoint_disjointed W) hm]
  apply congrArg Measure.sum
  funext i
  rw [← Measure.restrict_restrict_of_subset (μ := μ) (disjointed_le W i),
    ← Measure.restrict_restrict_of_subset (μ := ν) (disjointed_le W i),
    he (W i) (h i).1 (h i).2.1 (h i).2.2]

/-- Distributional trace on the actual domain with the prescribed a.e. jet. -/
theorem convex_distributional_trace (hc : ConvexOn ℝ S ψ)
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hh : ∀ᵐ y ∂volume.restrict (interior S), HessianAt ψ (H y) y) :
    ∃ m : Measure (Model.X n), SigmaFinite m ∧ m (interior S)ᶜ = 0 ∧
      TraceMeasureOn (interior S) ψ m ∧
      (∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ interior S → m V < ⊤) ∧
      m.singularPart volume ⟂ₘ volume ∧
      m = m.singularPart volume + (volume.restrict (interior S)).withDensity
        (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)) := by
  obtain ⟨m,hm,hz,ht,hs,he⟩ := convex_open_trace hc hh
  let f := fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)
  refine ⟨m,hm,hz,ht,fun V ho hk hi => (he V ho hk hi).1,hs,?_⟩
  have h₀ : m.restrict (interior S) = m :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
  have h₁ : (m.singularPart volume).restrict (interior S) = m.singularPart volume :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_mono (Measure.singularPart_le _ _) (ae_iff.mpr hz))
  have h₂ : m.restrict (interior S) =
      (m.singularPart volume + volume.withDensity f).restrict (interior S) := by
    apply open_chart_equality isOpen_interior
    intro V ho hk hi
    rw [Measure.restrict_add,restrict_withDensity ho.measurableSet]
    exact (he V ho hk hi).2
  rw [h₀,Measure.restrict_add,h₁,restrict_withDensity isOpen_interior.measurableSet] at h₂
  exact h₂

end Crossing.Contact
end
