import Frontier.BoundedTraceLift

/-! No escape of mass from tests with compact support. -/
open Set MeasureTheory Topology Filter
open scoped Topology CompactlySupported
noncomputable section
namespace Crossing.Contact
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {ι : X → Y} {g : Y → ℝ}

/-- A unit upper bound on the dense copy and compact support before
extension give an indicator bound on the compactification. -/
theorem trace_indicator_le (hi : Continuous ι) (hd : DenseRange ι)
    (hg : Continuous g) (hc : HasCompactSupport (g ∘ ι)) (hb : ∀ x, g (ι x) ≤ 1) :
    ∀ y, g y ≤ (range ι).indicator (fun _ => (1:ℝ)) y := by
  let K := ι '' tsupport (g ∘ ι)
  have hK : IsClosed K := (hc.isCompact.image hi).isClosed
  have h₁ : IsClosed (K ∪ {y | g y = 0}) := hK.union (isClosed_eq hg continuous_const)
  have h₂ : closure (range ι) ⊆ K ∪ {y | g y = 0} := by
    refine closure_minimal ?_ h₁
    rintro _ ⟨x,rfl⟩
    by_cases hx : g (ι x) = 0
    · exact Or.inr hx
    · exact Or.inl ⟨x,subset_closure (show x ∈ Function.support (g ∘ ι) from hx),rfl⟩
  intro y
  by_cases hy : y ∈ range ι
  · rw [indicator_of_mem hy]
    obtain ⟨x,rfl⟩ := hy
    exact hb x
  rw [indicator_of_notMem hy]
  rcases h₂ (hd y) with ⟨x,_,hx⟩ | hx
  · exact (hy ⟨x,hx⟩).elim
  exact le_of_eq hx

end Crossing.Contact
end
