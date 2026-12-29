module

public import Frontier.MaxCoupling

@[expose] public section

/-! Replacing a tail of the second marginal while leaving the rest of a
coupling untouched. No positive lower bound on the mass of the tail is needed. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

section MeasureSplice
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A finite source measure admits a joint measure with any target of
equal mass. This is the unnormalized product construction, including mass zero. -/
theorem coupling_of_equal_finite_mass (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    (hm : ν univ = μ univ) :
    ∃ ρ : Measure (X × Y), IsFiniteMeasure ρ ∧ ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν := by
  by_cases hz : μ univ = 0
  · refine ⟨0, inferInstance, ?_, ?_⟩
    · rw [Measure.map_zero, Measure.measure_univ_eq_zero.mp hz]
    · rw [Measure.map_zero, Measure.measure_univ_eq_zero.mp (hm.trans hz)]
  have hfin : μ univ ≠ ∞ := (measure_lt_top μ univ).ne
  let _ : IsFiniteMeasure ν := ⟨hm.trans_lt (measure_lt_top μ univ)⟩
  refine ⟨(μ univ)⁻¹ • μ.prod ν, Measure.smul_finite _ (ENNReal.inv_ne_top.mpr hz), ?_, ?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hm,
      smul_smul, ENNReal.inv_mul_cancel hz hfin, one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      smul_smul, ENNReal.inv_mul_cancel hz hfin, one_smul]

/-- Preserve the entire old restriction above A. The replacement has exactly
the first marginal of the discarded part and the new second marginal on C.
Finiteness of both tails follows from the original finite joint measure. -/
theorem splice_second_marginal {A C D : Set Y} {ν : Measure Y} {π : Measure (X × Y)}
    [IsFiniteMeasure π] (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAC : Disjoint A C) (hAD : Disjoint A D) (hm : ν C = ν D)
    (hsnd : π.map Prod.snd = ν.restrict (A ∪ D)) :
    ∃ ρ : Measure (X × Y), IsFiniteMeasure ρ ∧
      ρ.map Prod.fst = (π.restrict (Prod.snd ⁻¹' A)ᶜ).map Prod.fst ∧
      ρ.map Prod.snd = ν.restrict C ∧
      (π.restrict (Prod.snd ⁻¹' A) + ρ).map Prod.fst = π.map Prod.fst ∧
      (π.restrict (Prod.snd ⁻¹' A) + ρ).map Prod.snd = ν.restrict (A ∪ C) := by
  let S : Set (X × Y) := Prod.snd ⁻¹' A
  have hS : MeasurableSet S := measurable_snd hA
  have he : Aᶜ ∩ (A ∪ D) = D := by
    ext y
    exact ⟨fun h => h.2.resolve_left h.1,fun hy => ⟨fun ha =>
      Set.disjoint_left.mp hAD ha hy,Or.inr hy⟩⟩
  have hkeep : (π.restrict S).map Prod.snd = ν.restrict A := by
    dsimp only [S]
    rw [← Measure.restrict_map measurable_snd hA, hsnd, Measure.restrict_restrict hA,
      inter_eq_left.mpr subset_union_left]
  have hdrop : (π.restrict Sᶜ).map Prod.snd = ν.restrict D := by
    change (π.restrict (Prod.snd ⁻¹' Aᶜ)).map Prod.snd = _
    rw [← Measure.restrict_map measurable_snd hA.compl, hsnd, Measure.restrict_restrict hA.compl,
      he]
  have hmass : (ν.restrict C) univ = ((π.restrict Sᶜ).map Prod.fst) univ := by
    rw [Measure.restrict_apply_univ, hm, ← Measure.restrict_apply_univ (μ := ν) D, ← hdrop,
      Measure.map_apply measurable_snd MeasurableSet.univ,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, preimage_univ]
  obtain ⟨ρ,hfin,hfst,hs⟩ := coupling_of_equal_finite_mass _ _ hmass
  refine ⟨ρ,hfin,hfst,hs,?_,?_⟩
  · rw [Measure.map_add _ _ measurable_fst,hfst,← Measure.map_add _ _ measurable_fst,
      Measure.restrict_add_restrict_compl hS]
  · rw [Measure.map_add _ _ measurable_snd,hkeep,hs,Measure.restrict_union hAC hC]

end MeasureSplice

/-- A single new coupling works simultaneously for every nonnegative cost.
Only the upper envelope F needs to be measurable. No disjointness between
C and D is imposed. The original coupling already implies finite masses. -/
theorem splice_coupling {n : ℕ} {K A C D : Set (Model.X n)}
    {π : Measure (Model.X n × Model.X n)} (hK : MeasurableSet K)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAC : Disjoint A C) (hAD : Disjoint A D) (hm : volume C = volume D)
    (hπ : Model.coupling K (A ∪ D) π) :
    ∃ ν, Model.coupling K (A ∪ C) ν ∧
      ∀ (f : Model.X n × Model.X n → ℝ≥0∞) (F : Model.X n → ℝ≥0∞), Measurable F →
        (∀ x ∈ K, ∀ y ∈ C, f (x,y) ≤ F y) →
        (∫⁻ z, f z ∂ν) ≤ (∫⁻ z, f z ∂π) + ∫⁻ y in C, F y := by
  let _ : IsFiniteMeasure π := hπ.1
  let S : Set (Model.X n × Model.X n) := Prod.snd ⁻¹' A
  obtain ⟨ρ,hfin,hfst,hsnd,hfst',hsnd'⟩ :=
    splice_second_marginal hA hC hAC hAD hm hπ.2.2
  let _ : IsFiniteMeasure ρ := hfin
  refine ⟨π.restrict S + ρ, ⟨inferInstance, hfst'.trans hπ.2.1, hsnd'⟩, ?_⟩
  intro f F hF hb
  have hx : ∀ᵐ x ∂ρ.map Prod.fst, x ∈ K := by
    have hs : ρ.map Prod.fst ≤ volume.restrict K := by
      rw [hfst, ← hπ.2.1]
      exact Measure.map_mono Measure.restrict_le_self measurable_fst
    exact ae_mono hs (ae_restrict_mem hK)
  have hy : ∀ᵐ y ∂ρ.map Prod.snd, y ∈ C := by
    rw [hsnd]
    exact ae_restrict_mem hC
  rw [lintegral_add_measure]
  refine add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
  rw [← hsnd, lintegral_map hF measurable_snd]
  apply lintegral_mono_ae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx,
    ae_of_ae_map measurable_snd.aemeasurable hy] with z hz hz'
  exact hb z.1 hz z.2 hz'

end Crossing.Contact
end
