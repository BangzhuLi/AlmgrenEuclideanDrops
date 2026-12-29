module

public import Frontier.GaussStress

@[expose] public section

/-! From relative Rademacher differentiability to ordinary differentiability
on a domain with null boundary. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Crossing.Contact

theorem ae_diff_of_null_frontier {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {K : Set X} {Z : X → Y} {c : ℝ≥0} (hk : MeasurableSet K)
    (hfr : μ (frontier K) = 0) (hl : LipschitzOnWith c Z K) :
    ∀ᵐ x ∂μ.restrict K, DifferentiableAt ℝ Z x := by
  have hnf : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hfr
  filter_upwards [ae_restrict_mem hk, ae_restrict_of_ae hnf,
    hl.ae_differentiableWithinAt (μ := μ) hk] with x hx hn hd
  have hi : x ∈ interior K := by
    by_contra h
    exact hn ⟨subset_closure hx,h⟩
  exact hd.differentiableAt (mem_interior_iff_mem_nhds.mp hi)

end Crossing.Contact

