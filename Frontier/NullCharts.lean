module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-! A chart need not be injective to transfer null exceptional sets.
The exponent is the dimension of the parameter space. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology

namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]

/-- Transfer a property from differentiability points of a chart pullback.
No measurability of the property, of the covered subset or of its image is required. -/
theorem hausdorff_null_of_chart {Ω : Set X} {S : Set Y} {Q : Y → Prop}
    {F : X → Y} {V : Y → Y} {L M : ℝ≥0}
    (ho : IsOpen Ω) (hf : LipschitzOnWith L F Ω)
    (hv : LipschitzOnWith M (V ∘ F) Ω) (hs : S ⊆ F '' Ω)
    (hq : ∀ x ∈ Ω, DifferentiableAt ℝ (V ∘ F) x → Q (F x)) :
    hausdorffMeasure (Module.finrank ℝ X) {y | y ∈ S ∧ ¬ Q y} = 0 := by
  let μ : Measure X := hausdorffMeasure (Module.finrank ℝ X)
  let B := {x | x ∈ Ω ∧ ¬ Q (F x)}
  have hgood : ∀ᵐ x ∂μ, x ∈ Ω → Q (F x) := by
    apply (ae_restrict_iff' ho.measurableSet).mp
    filter_upwards [ae_restrict_mem ho.measurableSet,
      hv.ae_differentiableWithinAt (μ := μ) ho.measurableSet] with x hx hd
    exact hq x hx (hd.differentiableAt (ho.mem_nhds hx))
  have hb : μ B = 0 := by
    rw [ae_iff] at hgood
    refine measure_mono_null ?_ hgood
    intro x hx h
    exact hx.2 (h hx.1)
  have hsub : B ⊆ Ω := fun _ h => h.1
  have hnull := (hf.mono hsub).hausdorffMeasure_image_le
    (d := (Module.finrank ℝ X : ℝ)) (by simp)
  change hausdorffMeasure (Module.finrank ℝ X) B = 0 at hb
  rw [hb, mul_zero, nonpos_iff_eq_zero] at hnull
  refine measure_mono_null ?_ hnull
  rintro y ⟨hy, hn⟩
  obtain ⟨x, hx, rfl⟩ := hs hy
  exact ⟨x, ⟨hx, hn⟩, rfl⟩

/-- Pass to a compact surface from local exceptional sets.
The neighbourhoods may depend on the point and need not themselves be open. -/
theorem hausdorff_null_of_compact_local {Z : Type*} [EMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {d : ℝ} {S : Set Z} {Q : Z → Prop}
    (hs : IsCompact S)
    (h : ∀ z ∈ S, ∃ U ∈ 𝓝 z, hausdorffMeasure d {y | y ∈ S ∩ U ∧ ¬ Q y} = 0) :
    hausdorffMeasure d {y | y ∈ S ∧ ¬ Q y} = 0 := by
  classical
  choose! U hU hnull using h
  obtain ⟨t, hsub, hcov⟩ := hs.elim_nhds_subcover U hU
  let B (i : ↥t) := {y | y ∈ S ∩ U i ∧ ¬ Q y}
  have hb : ∀ i, hausdorffMeasure d (B i) = 0 := fun i => hnull i (hsub i i.property)
  refine measure_mono_null ?_ (measure_iUnion_null hb)
  rintro y ⟨hy, hn⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy)
  exact mem_iUnion.mpr ⟨⟨z,hz⟩, ⟨hy,hyz⟩, hn⟩

end Crossing.Contact
