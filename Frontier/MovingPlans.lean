module

public import Frontier.MaxCoupling
public import Frontier.PerimeterLSC

@[expose] public section

/-! Moving couplings and compactly supported first marginals. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E D : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}
  {ν : FiniteMeasure (Model.X n × Model.X n)} {l : Filter ℕ}

/-- Weak compactness for plans with a moving first marginal. We keep an
arbitrary refining filter, eliminating any countability requirement on
the weak topology. -/
theorem compact_varying_couplings (hD : IsCompact D) (he : Bornology.IsBounded E)
    (hE : MeasurableSet E) (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hπ : ∀ j, Model.coupling (S j) E (π j)) :
    ∃ (ν : FiniteMeasure (Model.X n × Model.X n)) (l : Filter ℕ),
      l.NeBot ∧ l ≤ atTop ∧ Tendsto π l (𝓝 ν) := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_isCompact (volume E).toNNReal
    (hD.prod he.isCompact_closure)
  have hmem (j : ℕ) : π j ∈ {μ : FiniteMeasure (Model.X n × Model.X n) |
      μ.mass ≤ (volume E).toNNReal ∧ μ (D ×ˢ closure E)ᶜ = 0} := by
    constructor
    · have hv : (π j : Measure (Model.X n × Model.X n)) univ = volume E := by
        simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using
          congrArg (fun μ : Measure (Model.X n) => μ univ) (hπ j).2.2
      change ((π j : Measure (Model.X n × Model.X n)) univ).toNNReal ≤ _
      rw [hv]
    · have hz : ∀ᵐ z ∂(π j : Measure (Model.X n × Model.X n)), z ∈ D ×ˢ closure E :=
        (coupling_ae_product (hs j) hE (hπ j)).mono fun _ hz' =>
          ⟨hsub j hz'.1,subset_closure hz'.2⟩
      change ((π j : Measure (Model.X n × Model.X n)) (D ×ˢ closure E)ᶜ).toNNReal = 0
      rw [show (π j : Measure (Model.X n × Model.X n)) (D ×ˢ closure E)ᶜ = 0 from ae_iff.mp hz, ENNReal.toNNReal_zero]
  obtain ⟨ν,_,hν⟩ := hc.exists_mapClusterPt_of_frequently
    (l := atTop) (f := π) (Eventually.of_forall hmem).frequently
  refine ⟨ν,comap π (𝓝 ν) ⊓ atTop,?_,inf_le_right,tendsto_comap.mono_left inf_le_left⟩
  simpa only [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] using hν

theorem restricted_volume_test_limit (hD : IsCompact D) (hk : MeasurableSet K)
    (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) {f : Model.X n → ℝ}
    (hf : Continuous f) :
    Tendsto (fun j => ∫ x in S j, f x) atTop (𝓝 (∫ x in K, f x)) := by
  have hi : IntegrableOn f D volume := hf.continuousOn.integrableOn_compact hD
  have hu : Integrable (D.indicator (fun x => ‖f x‖)) volume :=
    (integrable_indicator_iff hD.measurableSet).mpr hi.norm
  simp_rw [← integral_indicator (hs _), ← integral_indicator hk]
  refine tendsto_integral_of_dominated_convergence _
    (fun j => ((integrable_indicator_iff (hs j)).mpr (hi.mono_set (hsub j))).aestronglyMeasurable)
    hu (fun j => Eventually.of_forall fun x => ?_) ?_
  · by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact norm_indicator_le_norm_self _ _
    rw [indicator_of_notMem hx, indicator_of_notMem (mt (@hsub j x) hx),norm_zero]
  · filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with j hj
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem (hj.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt hj.mp h)]

end Crossing.Contact
end
