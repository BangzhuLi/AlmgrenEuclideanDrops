import Frontier.FluxCalibration

/-! Uniqueness of the entire flux law, including the polar direction.
The outer normal is a Borel function of position alone. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {V : Model.X n → Model.X n}

variable {μ ν : Measure (Model.X n)} {N M : Model.X n → Model.X n}

/-- Spatial Gauss-Green data, with the *outward* sign convention. -/
structure IsPerimeterNormal (E : Set (Model.X n)) (μ : Measure (Model.X n))
    (N : Model.X n → Model.X n) : Prop where
  localMass : IsPerimeterMeasure E μ
  measurable : Measurable N
  unit : ∀ᵐ x ∂μ, ‖N x‖ = 1
  gauss : ∀ V : Model.X n → Model.X n, ContDiff ℝ 1 V →
    (∃ B, ∀ y, ‖V y‖ ≤ B) → IntegrableOn (traceDiv V) E volume →
    (∫ y in E, traceDiv V y) = ∫ x, inner ℝ (N x) (V x) ∂μ

theorem IsPerimeterNormal.graph (h : IsPerimeterNormal E μ N) :
    FluxBoundary E (μ.map fun x => (x,N x)) := by
  have hm : Measurable (fun x => (x,N x)) := measurable_id.prodMk h.measurable
  constructor
  · rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,h.localMass.total]
  · exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_snd.norm measurable_const)).mpr h.unit
  · intro W hw hb hi
    rw [h.gauss W hw hb hi,integral_map (f := fun z => inner ℝ z.2 (W z.1)) hm.aemeasurable
      (continuous_snd.inner (hw.continuous.comp continuous_fst)).aestronglyMeasurable]

theorem IsPerimeterNormal.unique (h : IsPerimeterNormal E μ N)
    (g : IsPerimeterNormal E μ M) (he : Model.finitePerimeter E) : N =ᵐ[μ] M := by
  obtain ⟨W,hW,hw⟩ := exists_flux_calibration he
  have hlim {F : Model.X n → Model.X n} (hf : IsPerimeterNormal E μ F) :
      ∀ᵐ x ∂μ, Tendsto (fun i => W i x) atTop (𝓝 (F x)) := by
    have hq := hw _ hf.graph
    exact (ae_map_iff (measurable_id.prodMk hf.measurable).aemeasurable
      (measurableSet_tendsto_fun
        (fun i => (hW i).1.continuous.measurable.comp measurable_fst) measurable_snd)).mp hq
  filter_upwards [hlim h,hlim g] with x hx hy
  exact tendsto_nhds_unique hx hy

theorem FluxBoundary.has_normal (hs : FluxBoundary E σ) (he : Model.finitePerimeter E) :
    ∃ N, IsPerimeterNormal E (σ.map Prod.fst) N ∧
      ∀ τ, FluxBoundary E τ → τ = (σ.map Prod.fst).map (fun x => (x,N x)) := by
  obtain ⟨W,hW,hw⟩ := exists_flux_calibration he
  have hm i := (hW i).1.continuous.measurable
  have hl : ∀ᵐ x ∂σ.map Prod.fst, ∃ v, Tendsto (fun i => W i x) atTop (𝓝 v) := by
    rw [ae_map_iff measurable_fst.aemeasurable (measurableSet_exists_tendsto hm)]
    exact (hw _ hs).mono fun z hz => ⟨z.2,hz⟩
  obtain ⟨F,hF,hf⟩ := measurable_limit_of_tendsto_metrizable_ae (fun i => (hm i).aemeasurable) hl
  have heq (τ) (ht : FluxBoundary E τ) : ∀ᵐ z ∂τ, z.2 = F z.1 := by
    rw [(hs.first he).unique (ht.first he) he] at hf
    filter_upwards [hw _ ht,ae_of_ae_map measurable_fst.aemeasurable hf] with z h₁ h₂
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨F,⟨hs.first he,hF,?_,?_⟩,?_⟩
  · rw [ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hF.norm measurable_const)]
    filter_upwards [hs.unit,heq _ hs] with z hz ht
    exact ht ▸ hz
  · intro W hd hb hi
    rw [hs.gauss W hd hb hi,integral_map (f := fun x => inner ℝ (F x) (W x))
      measurable_fst.aemeasurable
        (((show Continuous (fun p : Model.X n × Model.X n => inner ℝ p.1 p.2) from
          continuous_fst.inner continuous_snd).measurable.comp
          (hF.prodMk hd.continuous.measurable)).aestronglyMeasurable)]
    exact integral_congr_ae ((heq _ hs).mono fun z hz => congrArg (fun a => inner ℝ a (W z.1)) hz)
  · intro τ ht
    rw [(hs.first he).unique (ht.first he) he,Measure.map_map
      (show Measurable (fun x => (x,F x)) from measurable_id.prodMk hF) measurable_fst]
    exact (Measure.map_id (μ := τ)).symm.trans
      (Measure.map_congr ((heq _ ht).mono fun z hz => Prod.ext rfl hz))

theorem exists_unique_fluxBoundary (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : ∃! τ, FluxBoundary E τ := by
  obtain ⟨τ,ht⟩ := exists_fluxBoundary hn he hv
  obtain ⟨_,_,hh⟩ := ht.has_normal he
  exact ⟨τ,ht,fun σ hs => (hh _ hs).trans (hh _ ht).symm⟩

theorem exists_perimeterNormal (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : ∃ μ N, IsPerimeterNormal E μ N := by
  obtain ⟨τ,ht⟩ := exists_fluxBoundary hn he hv
  obtain ⟨N,hN,_⟩ := ht.has_normal he
  exact ⟨_,N,hN⟩

end Crossing.Contact
end
