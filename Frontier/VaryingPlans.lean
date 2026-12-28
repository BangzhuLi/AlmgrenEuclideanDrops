import Frontier.MovingPlans

/-! Paper I §6.1. Tightness for moving sources and a fixed target.
Use the actual second marginal to handle unbounded targets and zero mass. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {S : ℕ → Set (Model.X n)} {D E : Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}

/-- The second marginal is a single finite measure. A compact subset of
the second factor therefore controls the tails of the whole family. -/
theorem varying_plans_tight (hD : IsCompact D) (hsub : ∀ j, S j ⊆ D)
    (hπ : ∀ j, Model.coupling (S j) E (π j)) :
    IsTightMeasureSet (Set.range fun j => (π j).toMeasure) := by
  let ξ := (π 0).map Prod.snd
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨T,hT,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ξ.toMeasure)) ε hε
  refine ⟨D ×ˢ T, hD.prod hT, ?_⟩
  rintro _ ⟨j,rfl⟩
  have h₁ : ∀ᵐ x ∂(π j).toMeasure.map Prod.fst, x ∈ D := by
    rw [(hπ j).2.1]
    exact ae_mono (Measure.restrict_mono (hsub j) le_rfl) (ae_restrict_mem hD.measurableSet)
  calc
    (π j).toMeasure (D ×ˢ T)ᶜ ≤ (π j).toMeasure (Prod.snd ⁻¹' Tᶜ) := by
      apply measure_mono_ae
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁] with z hz
      exact fun h ht => h ⟨hz,ht⟩
    _ = ξ.toMeasure Tᶜ := by
      rw [← Measure.map_apply measurable_snd hT.measurableSet.compl, (hπ j).2.2,
        ← (hπ 0).2.2]
      rfl
    _ ≤ ε := hB _ (mem_singleton _)

/-- Choose a refining filter using the finite-measure compactness
criterion, with no normalization or first-countability requirement. -/
theorem varying_plans_refinement
    (ht : IsTightMeasureSet (Set.range fun j => (π j).toMeasure))
    (hπ : ∀ j, Model.coupling (S j) E (π j)) :
    ∃ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot ∧ l ≤ atTop ∧ Tendsto π l (𝓝 ν) := by
  obtain ⟨u, -, hu, hlim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ i, 0 < u i) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have hT (i : ℕ) : ∃ T : Set (Model.X n × Model.X n), IsCompact T ∧
      ∀ j, (π j).toMeasure Tᶜ ≤ u i := by
    obtain ⟨T,hT,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      ht (u i) (by exact_mod_cast hu i)
    exact ⟨T,hT,fun j => hB _ (mem_range_self j)⟩
  choose T hTc hTb using hT
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (volume E).toNNReal hlim hTc (Or.inl inferInstance)
  have hmem (j : ℕ) : π j ∈ {μ : FiniteMeasure (Model.X n × Model.X n) |
      μ.mass ≤ (volume E).toNNReal ∧ ∀ i, μ (T i)ᶜ ≤ u i} := by
    constructor
    · have hv : (π j).toMeasure univ = volume E := by
        simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using
          congrArg (fun μ : Measure (Model.X n) => μ univ) (hπ j).2.2
      change ((π j).toMeasure univ).toNNReal ≤ _
      rw [hv]
    · intro i
      change ((π j).toMeasure (T i)ᶜ).toNNReal ≤ u i
      simpa only [ENNReal.toNNReal_coe] using
        ENNReal.toNNReal_mono ENNReal.coe_ne_top (hTb i j)
  obtain ⟨ν,_,hν⟩ := hc.exists_mapClusterPt_of_frequently
    (l := atTop) (f := π) (Eventually.of_forall hmem).frequently
  refine ⟨comap π (𝓝 ν) ⊓ atTop,ν,?_,inf_le_right,tendsto_comap.mono_left inf_le_left⟩
  simpa only [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] using hν

end Crossing.Contact
end
