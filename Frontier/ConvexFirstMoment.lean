module

public import Frontier.GapIdentity
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! A compact source and a finite target of finite first moment suffice for
attainment of the Euclidean linear comparison. All measures are unnormalized.
No bound on the target, second moment, potential integrability, coercivity,
strict convexity, or regular boundary of either set is needed. -/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}

/-- Prokhorov compactness at a fixed pair of marginals. For every tolerance
the *same* compact subset of the second factor works for every coupling.
This also covers zero total mass and an empty family of couplings. -/
theorem compact_couplings_of_finite_volume (hk : IsCompact K) (hv : volume E < ∞) :
    IsCompact {π : FiniteMeasure (Model.X n × Model.X n) | Model.coupling K E π} := by
  let μ : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict K, ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩⟩
  let ν : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict E, ⟨by rw [restrict_apply_univ]; exact hv⟩⟩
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
  obtain ⟨u, -, hu, hlim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ i, 0 < u i) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have hT (i : ℕ) : ∃ T : Set (Model.X n), IsCompact T ∧ (ν : Measure (Model.X n)) Tᶜ ≤ u i := by
    obtain ⟨T,hT,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ν : Measure (Model.X n)))) (u i) (by exact_mod_cast hu i)
    exact ⟨T,hT,hB _ (mem_singleton _)⟩
  choose T hTc hTb using hT
  have hcomp := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le μ.mass hlim
    (fun i => hk.prod (hTc i)) (Or.inl inferInstance)
  refine hcomp.of_isClosed_subset hclosed ?_
  intro π hπ
  have hπ' : Model.coupling K E π := hπ
  constructor
  · have hmap : π.map Prod.fst = μ := FiniteMeasure.toMeasure_injective hπ'.2.1
    simpa only [← hmap, FiniteMeasure.mass, FiniteMeasure.map_apply _ measurable_fst MeasurableSet.univ,
      preimage_univ] using (le_rfl : π Set.univ ≤ π Set.univ)
  · intro i
    have h₁ : ∀ᵐ x ∂(π : Measure (Model.X n × Model.X n)).map Prod.fst, x ∈ K := by
      rw [hπ'.2.1]
      exact ae_restrict_mem hk.measurableSet
    have hb : (π : Measure (Model.X n × Model.X n)) (K ×ˢ T i)ᶜ ≤ u i := by
      calc
        _ ≤ (π : Measure (Model.X n × Model.X n)) (Prod.snd ⁻¹' (T i)ᶜ) := by
          apply measure_mono_ae
          filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁] with z hz
          exact fun h ht => h ⟨hz,ht⟩
        _ = (ν : Measure (Model.X n)) (T i)ᶜ := by
          rw [← Measure.map_apply measurable_snd (hTc i).measurableSet.compl, hπ'.2.2]
          rfl
        _ ≤ _ := hTb i
    change ((π : Measure (Model.X n × Model.X n)) (K ×ˢ T i)ᶜ).toNNReal ≤ u i
    simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hb

/-- Weak lower semicontinuity for a continuous nonnegative, possibly
unbounded integrand. The real integral is used only on measures where
integrability is known. -/
theorem lowerSemicontinuousOn_nonneg_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set (FiniteMeasure X)} {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    (hi : ∀ μ ∈ S, Integrable f (μ : Measure X)) :
    LowerSemicontinuousOn (fun μ : FiniteMeasure X => ∫ x, f x ∂(μ : Measure X)) S := by
  let d := fun (i : ℕ) (x : X) => min (f x) (i : ℝ)
  have hc (i) : Continuous (d i) := hf.min continuous_const
  have hnorm (i x) : ‖d i x‖ = d i x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h₀ x) (Nat.cast_nonneg i))]
  have hb (i x) : ‖d i x‖ ≤ (i : ℝ) := (hnorm i x).trans_le (min_le_right _ _)
  intro μ hμ y hy
  have hlim : Tendsto (fun i => ∫ x, d i x ∂(μ : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun i => (hc i).aestronglyMeasurable) (hi μ hμ)
      (fun i => Eventually.of_forall fun x => (hnorm i x).trans_le (min_le_left _ _)) ?_
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with i hi'
    exact (min_eq_left hi').symm
  obtain ⟨i,hi'⟩ := (hlim.eventually (lt_mem_nhds hy)).exists
  let b := BoundedContinuousFunction.ofNormedAddCommGroup (d i) (hc i) (i : ℝ) (hb i)
  have hcont : Continuous (fun ν : FiniteMeasure X => ∫ x, d i x ∂(ν : Measure X)) :=
    FiniteMeasure.continuous_integral_boundedContinuousFunction b
  filter_upwards [eventually_mem_nhdsWithin,
    hcont.continuousWithinAt.eventually (lt_mem_nhds hi')] with ν hν hν'
  have hj : Integrable (d i) (ν : Measure X) :=
    (integrable_const (i : ℝ)).mono' (hc i).aestronglyMeasurable (Eventually.of_forall (hb i))
  exact lt_of_lt_of_le hν' (integral_mono hj (hi ν hν) (fun _ => min_le_left _ _))


/-- Weak lower semicontinuity from common continuous minorants. The
comparison and convergence may use a different full-measure set for
each admissible measure. -/
theorem lowerSemicontinuousOn_integral_of_ae_minorants
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set (FiniteMeasure X)} {f : X → ℝ} {d : ℕ → X → ℝ}
    (hc : ∀ i, Continuous (d i)) (h₀ : ∀ i x, 0 ≤ d i x)
    (hi : ∀ μ ∈ S, Integrable f (μ : Measure X))
    (ha : ∀ μ ∈ S, ∀ᵐ x ∂(μ : Measure X),
      (∀ i, d i x ≤ f x) ∧ Tendsto (fun i => d i x) atTop (𝓝 (f x))) :
    LowerSemicontinuousOn (fun μ : FiniteMeasure X => ∫ x, f x ∂(μ : Measure X)) S := by
  have hb (i) (μ) (hμ : μ ∈ S) : ∀ᵐ x ∂(μ : Measure X), ‖d i x‖ ≤ f x := by
    filter_upwards [ha μ hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ i x)]
    exact hx.1 i
  have hj (i) (μ) (hμ : μ ∈ S) : Integrable (d i) (μ : Measure X) :=
    (hi μ hμ).mono' (hc i).aestronglyMeasurable (hb i μ hμ)
  intro μ hμ y hy
  have hlim := tendsto_integral_of_dominated_convergence (F := d) (f := f) f
    (fun i => (hc i).aestronglyMeasurable) (hi μ hμ)
    (fun i => hb i μ hμ) ((ha μ hμ).mono (fun _ hx => hx.2))
  obtain ⟨i,hi'⟩ := (hlim.eventually (lt_mem_nhds hy)).exists
  have hl := lowerSemicontinuousOn_nonneg_integral (hc i) (h₀ i) (hj i)
  filter_upwards [eventually_mem_nhdsWithin, hl μ hμ y hi'] with ν hν hν'
  exact lt_of_lt_of_le hν' (integral_mono_ae (hj i ν hν) (hi ν hν)
    ((ha ν hν).mono (fun _ hx => hx.1 i)))

/-- For a possibly nonsmooth convex potential, one-sided directional
secants bound the correlation from above. They converge at every point
of differentiability. The nonnegative clipped deficits therefore give
continuous minorants without requiring integrability of g on the target. -/
theorem lowerSemicontinuousOn_correlation_deficit
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K) (he : MeasurableSet E)
    (hi : IntegrableOn id E) {L : ℝ} (hL : ∀ x ∈ K, ‖gradient g x‖ ≤ L) :
    LowerSemicontinuousOn
      (fun π : FiniteMeasure (Model.X n × Model.X n) =>
        ∫ z, L * ‖z.2‖ - inner ℝ (gradient g z.1) z.2 ∂(π : Measure (Model.X n × Model.X n)))
      {π : FiniteMeasure (Model.X n × Model.X n) | Model.coupling K E π} := by
  obtain ⟨t,_,ht,ht0⟩ :
      ∃ t : ℕ → ℝ, StrictAnti t ∧ (∀ i, 0 < t i) ∧ Tendsto t atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  let d := fun (i : ℕ) (z : Model.X n × Model.X n) =>
    max (L * ‖z.2‖ - (t i)⁻¹ • (g (z.1 + t i • z.2) - g z.1)) 0
  have hgc := hg.locallyLipschitz.continuous
  have hdc (i) : Continuous (d i) := by unfold d; fun_prop
  refine lowerSemicontinuousOn_integral_of_ae_minorants hdc (fun _ _ => le_max_right _ _) ?_ ?_
  · intro π hπ
    obtain ⟨_,hB⟩ := coupling_correlation_bound hg hk he hi
    obtain ⟨hj,_⟩ := lift_marginal_integral (g := fun y => L * ‖y‖)
      measurable_snd hπ.2.2 (hi.norm.const_mul L)
    exact hj.sub (hB π hπ).1
  intro π hπ
  filter_upwards [coupling_ae_product hk.measurableSet he hπ, coupling_differentiable_ae hg hπ]
    with z hz hx
  have hb : 0 ≤ L * ‖z.2‖ - inner ℝ (gradient g z.1) z.2 := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hL _ hz.1) (norm_nonneg _))
  constructor
  · intro i
    apply max_le _ hb
    refine sub_le_sub le_rfl ?_
    have hs : g z.1 + inner ℝ (gradient g z.1) ((z.1 + t i • z.2) - z.1) ≤
        g (z.1 + t i • z.2) :=
      OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hx.hasFDerivAt _ (mem_univ _)
    rw [add_sub_cancel_left, real_inner_smul_right] at hs
    rw [smul_eq_mul, le_inv_mul_iff₀ (ht i)]
    linarith only [hs]
  · have ht' : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0,Eventually.of_forall ht⟩
    have hd := (hx.hasFDerivAt.hasLineDerivAt z.2).tendsto_slope_zero_right.comp ht'
    rw [← inner_gradient_left] at hd
    have hdd := (hd.const_sub (L * ‖z.2‖)).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left hb] at hdd
    exact hdd


/-- A maximizing plan for any finite convex potential and any
finite-first-moment target of the same volume as the compact source.
Neither the source nor the target need have a regular boundary. -/
theorem maximize_coupling_first_moment
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      ∀ ν, Model.coupling K E ν →
        (∫ z, Model.linearCost g z ∂ν) ≤ (∫ z, Model.linearCost g z ∂π) := by
  obtain ⟨L,_,hL⟩ := convex_gradient_bounded_on_compact hg hk
  let d := fun z : Model.X n × Model.X n => L * ‖z.2‖ - inner ℝ (gradient g z.1) z.2
  have hd (π : Measure (Model.X n × Model.X n)) (hπ : Model.coupling K E π) :
      (∫ z, d z ∂π) = (∫ y in E, L * ‖y‖) - (∫ z, inner ℝ (gradient g z.1) z.2 ∂π) := by
    obtain ⟨_,hB⟩ := coupling_correlation_bound hg hk he hi
    obtain ⟨hj,hj'⟩ := lift_marginal_integral (g := fun y => L * ‖y‖)
      measurable_snd hπ.2.2 (hi.norm.const_mul L)
    unfold d
    rw [integral_sub hj (hB π hπ).1, hj']
  obtain ⟨π₀,h₀⟩ := coupling_of_equal_volume hk hm
  have hl := lowerSemicontinuousOn_correlation_deficit hg hk he hi hL
  obtain ⟨π,hπ,hmin⟩ := hl.exists_isMinOn ⟨⟨π₀,h₀.1⟩,h₀⟩
    (compact_couplings_of_finite_volume hk (hm.trans_lt hk.measure_lt_top))
  obtain ⟨hj,hj'⟩ := coupling_linear_identity hg hk he hi hπ
  refine ⟨π,hπ,hj,?_⟩
  intro ν hν
  have hle : (∫ z, d z ∂(π : Measure (Model.X n × Model.X n))) ≤ (∫ z, d z ∂ν) :=
    hmin (show (⟨ν,hν.1⟩ : FiniteMeasure _) ∈
      {ρ : FiniteMeasure (Model.X n × Model.X n) | Model.coupling K E ρ} from hν)
  rw [hd π hπ,hd ν hν] at hle
  rw [hj', (coupling_linear_identity hg hk he hi hν).2]
  linarith only [hle]
/-- The real gap is represented exactly by a maximizing plan. The source
and target need not be regular; for a geometric interpretation the
perimeters must additionally be finite. -/
theorem gap_attained_first_moment
    (hc : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨π,hπ,hj,hmax⟩ := maximize_coupling_first_moment hc hk he hm hi
  refine ⟨π,hπ,hj,le_antisymm ?_ ?_⟩
  · exact (gap_le_iff_forall_couplings hc hk he hm hi).mpr
      (fun ν hν => add_le_add le_rfl (hmax ν hν))
  · exact (gap_le_iff_forall_couplings hc hk he hm hi).mp le_rfl π hπ


end Crossing.Contact
end
