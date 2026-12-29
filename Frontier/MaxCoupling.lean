module

public import Frontier.Model
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)}

/-- Both marginals are the unnormalized restricted volumes. The second
set need not be closed; its closure suffices for compactness. -/
theorem coupling_ae_product (hk : MeasurableSet K) (hE : MeasurableSet E)
    {π : Measure (Model.X n × Model.X n)} (hπ : Model.coupling K E π) :
    ∀ᵐ z ∂π, z ∈ K ×ˢ E := by
  have h₁ : ∀ᵐ x ∂π.map Prod.fst, x ∈ K := by
    rw [hπ.2.1]
    exact ae_restrict_mem hk
  have h₂ : ∀ᵐ y ∂π.map Prod.snd, y ∈ E := by
    rw [hπ.2.2]
    exact ae_restrict_mem hE
  exact (ae_of_ae_map measurable_fst.aemeasurable h₁).and
    (ae_of_ae_map measurable_snd.aemeasurable h₂)

/-- Compactness in the weak topology of finite measures, with no
normalization or nonzero-mass hypothesis. -/
theorem compact_couplings (hk : IsCompact K) (he : Bornology.IsBounded E)
    (hE : MeasurableSet E) :
    IsCompact {π : FiniteMeasure (Model.X n × Model.X n) | Model.coupling K E π} := by
  let μ : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict K, ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩⟩
  let ν : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict E, ⟨by rw [restrict_apply_univ]; exact he.measure_lt_top⟩⟩
  let A := {π : FiniteMeasure (Model.X n × Model.X n) | Model.coupling K E π}
  have hA : A = {π : FiniteMeasure (Model.X n × Model.X n) | π.map Prod.fst = μ} ∩
      {π | π.map Prod.snd = ν} := by
    ext π
    constructor
    · intro h
      exact ⟨FiniteMeasure.toMeasure_injective h.2.1, FiniteMeasure.toMeasure_injective h.2.2⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨π.2, congrArg FiniteMeasure.toMeasure h₁, congrArg FiniteMeasure.toMeasure h₂⟩
  have hclosed : IsClosed A := by
    rw [hA]
    exact (isClosed_eq (FiniteMeasure.continuous_map continuous_fst) continuous_const).inter
      (isClosed_eq (FiniteMeasure.continuous_map continuous_snd) continuous_const)
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_isCompact μ.mass
    (hk.prod he.isCompact_closure)
  refine hcomp.of_isClosed_subset hclosed ?_
  intro π hπ
  have hπ' : Model.coupling K E π := hπ
  constructor
  · have hmap : π.map Prod.fst = μ := FiniteMeasure.toMeasure_injective hπ'.2.1
    simpa only [← hmap, FiniteMeasure.mass, FiniteMeasure.map_apply _ measurable_fst MeasurableSet.univ,
      preimage_univ] using (le_rfl : π Set.univ ≤ π Set.univ)
  · have hz : ∀ᵐ z ∂(π : Measure _), z ∈ K ×ˢ closure E :=
      (coupling_ae_product hk.measurableSet hE hπ').mono fun _ h => ⟨h.1,subset_closure h.2⟩
    change (((π : Measure _) (K ×ˢ closure E)ᶜ).toNNReal = 0)
    rw [show (π : Measure _) (K ×ˢ closure E)ᶜ = 0 from ae_iff.mp hz, ENNReal.toNNReal_zero]

/-- A continuous cost can be unbounded on the ambient space. Clip only
outside a common bound on the compact set carrying every coupling. -/
theorem maximize_continuous_coupling (hk : IsCompact K) (he : Bornology.IsBounded E)
    (hE : MeasurableSet E) {c : Model.X n × Model.X n → ℝ} (hC : Continuous c)
    (hne : ∃ π, Model.coupling K E π) :
    ∃ π, Model.coupling K E π ∧ Integrable c π ∧
      ∀ ν, Model.coupling K E ν → (∫ z, c z ∂ν) ≤ (∫ z, c z ∂π) := by
  obtain ⟨C,hB⟩ := (hk.prod he.isCompact_closure).exists_bound_of_continuousOn hC.continuousOn
  let d := fun z => max (-|C|) (min (c z) |C|)
  have hdc : Continuous d := continuous_const.max (hC.min continuous_const)
  have hdb (z) : ‖d z‖ ≤ |C| := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg C)) (min_le_right _ _)⟩
  let b := BoundedContinuousFunction.ofNormedAddCommGroup d hdc |C| hdb
  have heq (π : Measure (Model.X n × Model.X n)) (hπ : Model.coupling K E π) :
      c =ᵐ[π] (fun z => b z) := by
    filter_upwards [coupling_ae_product hk.measurableSet hE hπ] with z hz
    have hz' := hB z ⟨hz.1, subset_closure hz.2⟩
    rw [Real.norm_eq_abs] at hz'
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hz'.trans (le_abs_self C))
    change c z = max (-|C|) (min (c z) |C|)
    rw [min_eq_left h₂, max_eq_right h₁]
  obtain ⟨π₀,h₀⟩ := hne
  obtain ⟨π,hπ,hmax⟩ := (compact_couplings hk he hE).exists_isMaxOn
    ⟨⟨π₀,h₀.1⟩,h₀⟩ (FiniteMeasure.continuous_integral_boundedContinuousFunction b).continuousOn
  refine ⟨π,hπ,?_,?_⟩
  · have hi : Integrable d (π : Measure _) :=
      (integrable_const |C|).mono' hdc.aestronglyMeasurable (Eventually.of_forall hdb)
    exact hi.congr (heq π hπ).symm
  · intro ν hν
    rw [integral_congr_ae (heq ν hν), integral_congr_ae (heq π hπ)]
    exact hmax (show (⟨ν,hν.1⟩ : FiniteMeasure _) ∈ _ from hν)

/-- Maximization for the first-order transport term in the Euclidean
comparison. The target is merely measurable and bounded. -/
theorem maximize_coupling {g : Model.X n → ℝ}
    (hk : IsCompact K) (he : Bornology.IsBounded E) (hE : MeasurableSet E)
    (hg : ContDiff ℝ 2 g) (hne : ∃ π, Model.coupling K E π) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      ∀ ν, Model.coupling K E ν →
        (∫ z, Model.linearCost g z ∂ν) ≤ (∫ z, Model.linearCost g z ∂π) := by
  have hgrad : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.continuous.comp
      (hg.continuous_fderiv (by decide))
  exact maximize_continuous_coupling hk he hE
    ((hgrad.comp continuous_fst).inner (continuous_snd.sub continuous_fst)) hne

/-- Equal finite volumes produce the required admissible plan. In the
zero-mass case the zero plan suffices; otherwise use the product divided
by one copy of the common mass. -/
theorem coupling_of_equal_volume (hk : IsCompact K) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π := by
  by_cases hz : volume K = 0
  · refine ⟨0, inferInstance, ?_, ?_⟩
    · rw [Measure.map_zero, Measure.restrict_eq_zero.mpr hz]
    · rw [Measure.map_zero, Measure.restrict_eq_zero.mpr (hm.trans hz)]
  let μ := volume.restrict K
  let ν := volume.restrict E
  have hμ : μ univ = volume K := restrict_apply_univ K
  have hν : ν univ = volume K := (restrict_apply_univ E).trans hm
  have hfin : volume K < ∞ := hk.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt hfin⟩
  have : IsFiniteMeasure ν := ⟨hν.trans_lt hfin⟩
  refine ⟨(volume K)⁻¹ • μ.prod ν, ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hz))
      (measure_lt_top _ _)
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hν,
      smul_smul, ENNReal.inv_mul_cancel hz hfin.ne, one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, hμ,
      smul_smul, ENNReal.inv_mul_cancel hz hfin.ne, one_smul]

theorem maximize_coupling_of_mass {g : Model.X n → ℝ}
    (hk : IsCompact K) (he : Bornology.IsBounded E) (hE : MeasurableSet E)
    (hg : ContDiff ℝ 2 g) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      ∀ ν, Model.coupling K E ν →
        (∫ z, Model.linearCost g z ∂ν) ≤ (∫ z, Model.linearCost g z ∂π) :=
  maximize_coupling hk he hE hg (coupling_of_equal_volume hk hm)

end Crossing.Contact
end
