import Mathlib.MeasureTheory.Measure.Support
import Frontier.UnboundedPair

/-! The dual domain on the actual target region of Paper I §4.
The statement has no dependence on bounded support. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {σ : Measure X} {φ : X → ℝ}

theorem ae_inside_support_hull (μ : Measure X) [μ.IsAddHaarMeasure] (hb : σ ≪ μ) :
    ∀ᵐ y ∂σ, y ∈ interior (convexHull ℝ σ.support) := by
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (convexHull ℝ σ.support) := ae_iff.mpr
    (by simpa using (convex_convexHull ℝ σ.support).addHaar_frontier μ)
  have hm : ∀ᵐ y ∂σ, y ∈ σ.support := Measure.support_mem_ae
  filter_upwards [hm,hf.filter_mono hb.ae_le] with y hy hn
  by_contra h
  exact hn ⟨subset_closure (subset_convexHull ℝ _ hy),h⟩

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem dualDomain_support_hull (hi : ∀ᵐ y ∂σ, y ∈ interior (dualDomain φ)) :
    interior (convexHull ℝ σ.support) ⊆ interior (dualDomain φ) := by
  have hc := (dualValue_convex φ).1
  have hsub : σ.support ⊆ closure (interior (dualDomain φ)) :=
    Measure.support_subset_of_isClosed isClosed_closure
      (show ∀ᵐ y ∂σ, y ∈ closure (interior (dualDomain φ)) from
        hi.mono fun _ hy => subset_closure hy)
  have hh := convexHull_min hsub hc.interior.closure
  intro x hx
  have h : x ∈ interior (closure (interior (dualDomain φ))) := interior_mono hh hx
  have hn : (interior (dualDomain φ)).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,closure_empty,interior_empty] at h
    exact h
  have he := hc.interior_closure_eq_interior_of_nonempty_interior hn
  rw [← he]
  exact interior_mono (closure_mono interior_subset) h

end Crossing.Alex
end
