import Frontier.GapPerimeter

/-! Spend one independent extra draw from the target for each exceptional point.
Select a destination based on the source and send a fresh independent source
to the other destination. Neither marginal sees which draw was selected. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [MeasurableSpace X]

theorem map_exchange_pair {Z : Type*} [MeasurableSpace Z] (ζ : Measure Z)
    {f g h k : Z → X} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hk : Measurable k) (hs : ∀ z, (f z = h z ∧ g z = k z) ∨ (f z = k z ∧ g z = h z)) :
    ζ.map f + ζ.map g = ζ.map h + ζ.map k := by
  ext s hS
  rw [Measure.add_apply,Measure.add_apply,Measure.map_apply hf hS,Measure.map_apply hg hS,
    Measure.map_apply hh hS,Measure.map_apply hk hS,← lintegral_indicator_one (hf hS),
    ← lintegral_indicator_one (hg hS),← lintegral_indicator_one (hh hS),
    ← lintegral_indicator_one (hk hS),← lintegral_add_left (measurable_one.indicator (hf hS)),
    ← lintegral_add_left (measurable_one.indicator (hh hS))]
  refine lintegral_congr fun z => ?_
  have hi (a : Z → X) : (a ⁻¹' s).indicator (1 : Z → ℝ≥0∞) z =
      s.indicator (1 : X → ℝ≥0∞) (a z) := by
    by_cases h : a z ∈ s
    · rw [indicator_of_mem (show z ∈ a ⁻¹' s from h),indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show z ∉ a ⁻¹' s from h),indicator_of_notMem h]
  rw [hi,hi,hi,hi]
  rcases hs z with hz|hz
  · rw [hz.1,hz.2]
  · rw [hz.1,hz.2,add_comm]

/-- All masses are unnormalized. The first and last slots are targets,
the middle slot is the first source. -/
def exchangePlan (μ ν δ : Measure X) (f g : X × X × X → X) : Measure (X × X) :=
  let ξ := δ.prod (μ.prod ν)
  (μ univ) • ξ.map (fun z => (z.2.1,f z)) + μ.prod (ξ.map g)

theorem exchange_marginals {μ ν δ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure δ] {v m : ℝ≥0∞} {f g : X × X × X → X}
    (hμ : μ univ = v) (hν : ν univ = v) (hδ : δ univ = m)
    (hf : Measurable f) (hg : Measurable g)
    (hs : ∀ z, (f z = z.1 ∧ g z = z.2.2) ∨ (f z = z.2.2 ∧ g z = z.1)) :
    (exchangePlan μ ν δ f g).map Prod.fst = (v*v*(m+m)) • μ ∧
    (exchangePlan μ ν δ f g).map Prod.snd = (v*v) • (v • δ + m • ν) := by
  let ξ := δ.prod (μ.prod ν)
  have htot : (μ.prod ν) univ = v*v := by
    rw [← univ_prod_univ,Measure.prod_prod,hμ,hν]
  have hm : (ξ.map g) univ = m*(v*v) := by
    rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ]
    unfold ξ
    rw [← univ_prod_univ,Measure.prod_prod,hδ,htot]
  have hw : Measurable (fun z : X × X × X => (z.2.1,f z)) :=
    (measurable_fst.comp measurable_snd).prodMk hf
  have h1 : ξ.map (fun z => z.2.1) = (m*v) • μ := by
    change ξ.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    unfold ξ
    rw [Measure.map_snd_prod,Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,hν,hδ,smul_smul]
  have h2 : ξ.map f + ξ.map g = (v*v) • δ + (m*v) • ν := by
    rw [map_exchange_pair ξ hf hg measurable_fst (measurable_snd.comp measurable_snd) hs,
      ← Measure.map_map measurable_snd measurable_snd]
    unfold ξ
    rw [Measure.map_fst_prod,Measure.map_snd_prod,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod,hμ,hδ,htot,smul_smul]
  let W := fun z : X × X × X => (z.2.1,f z)
  change ((μ univ) • ξ.map W + μ.prod (ξ.map g)).map Prod.fst = _ ∧
    ((μ univ) • ξ.map W + μ.prod (ξ.map g)).map Prod.snd = _
  unfold W
  constructor
  · rw [Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hw,Measure.map_fst_prod,hμ,hm]
    change v • ξ.map (fun z => z.2.1) + _ = _
    rw [h1,smul_smul,← add_smul]
    congr 1
    ring
  · rw [Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd hw,Measure.map_snd_prod,hμ]
    change v • ξ.map f + v • ξ.map g = _
    rw [← smul_add,h2,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    congr 2 <;> ring

end Crossing.Contact
end
