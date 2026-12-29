module

public import Frontier.Cycles
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-! Equal-mass reduction for the two bounded marginals in §5. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]

/-- The plan has the specified marginals and is concentrated on a nonempty
cyclically monotone relation whose second coordinates have norm at most R. -/
def CyclicPlan (ν σ : Measure X) (R : ℝ≥0) : Prop :=
  ∃ (π : Measure (X × X)) (Γ : Set (X × X)),
    π.map Prod.fst = ν ∧ π.map Prod.snd = σ ∧ Γ.Nonempty ∧ Crossing.Cycles.Cyclic Γ ∧
      (∀ w ∈ Γ, ‖w.2‖ ≤ R) ∧ ∀ᵐ w ∂π, w ∈ Γ

/-- Rescaling both marginals by the same constant leaves the relation unchanged.
The probability case is an explicit input to this reduction. -/
theorem cyclicPlan_of_probability {ν σ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {C R : ℝ≥0} (hm : ν univ = σ univ) (hn : ν univ ≠ 0)
    (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (gen : ∀ ν' σ' : Measure X, IsProbabilityMeasure ν' → IsProbabilityMeasure σ' →
      (∀ᵐ x ∂ν', ‖x‖ ≤ C) → (∀ᵐ y ∂σ', ‖y‖ ≤ R) → CyclicPlan ν' σ' R) :
    CyclicPlan ν σ R := by
  have hν : IsProbabilityMeasure ((ν univ)⁻¹ • ν) :=
    ⟨ENNReal.inv_mul_cancel hn (measure_ne_top _ _)⟩
  have hσ : IsProbabilityMeasure ((ν univ)⁻¹ • σ) := by
    rw [hm]
    exact ⟨ENNReal.inv_mul_cancel (fun h => hn (hm.trans h)) (measure_ne_top _ _)⟩
  obtain ⟨π, Γ, h₁, h₂, hne, hcy, hb, hπ⟩ :=
    gen _ _ hν hσ (ae_smul_measure hc _) (ae_smul_measure hr _)
  refine ⟨ν univ • π, Γ, ?_, ?_, hne, hcy, hb, ae_smul_measure hπ _⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, h₁, smul_smul,
      ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, h₂, smul_smul,
      ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_smul]

/-- The source p pushes the restriction to K. Both marginal mass identities
and both essential bounds follow before any transport plan is selected. -/
theorem cyclicPlan_restrict_map [BorelSpace X] {μ : Measure X} {K E : Set X}
    {p : X → X} {C R : ℝ≥0} (hk : MeasurableSet K) (he : MeasurableSet E)
    (hp : AEMeasurable p (μ.restrict K)) (hm : μ K = μ E)
    (hn : μ K ≠ 0) (hf : μ K ≠ ⊤)
    (hc : ∀ x ∈ K, ‖p x‖ ≤ C) (hr : ∀ y ∈ E, ‖y‖ ≤ R)
    (gen : ∀ ν' σ' : Measure X, IsProbabilityMeasure ν' → IsProbabilityMeasure σ' →
      (∀ᵐ x ∂ν', ‖x‖ ≤ C) → (∀ᵐ y ∂σ', ‖y‖ ≤ R) → CyclicPlan ν' σ' R) :
    CyclicPlan ((μ.restrict K).map p) (μ.restrict E) R := by
  have hKfin : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hf
  have hEfin : IsFiniteMeasure (μ.restrict E) :=
    isFiniteMeasure_restrict.mpr (fun h => hf (hm.trans h))
  have hmass : (μ.restrict K).map p univ = μ K := by
    rw [Measure.map_apply_of_aemeasurable hp MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  have hC : ∀ᵐ t ∂(μ.restrict K).map p, ‖t‖ ≤ C := by
    apply (ae_map_iff hp (measurableSet_le measurable_norm measurable_const)).mpr
    exact (ae_restrict_mem hk).mono hc
  refine cyclicPlan_of_probability ?_ (fun h => hn (hmass.symm.trans h)) hC
    ((ae_restrict_mem he).mono hr) gen
  rw [hmass, Measure.restrict_apply_univ, hm]

end Crossing.OT
