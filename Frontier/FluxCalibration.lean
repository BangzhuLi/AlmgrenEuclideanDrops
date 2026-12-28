import Frontier.PerimeterMeasure

/-! Calibration by a common sequence of compact fields. The tests
depend on the set alone and do not depend on the choice of flux law. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {V : Model.X n → Model.X n}

theorem exists_flux_test_near (E : Set (Model.X n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, Model.test W univ ∧ (Model.perimeter E).toReal - ε < ∫ x in E, traceDiv W x := by
  by_contra! h
  let a := (Model.perimeter E).toReal - ε
  have ha : 0 ≤ a := by
    have hz : Model.test (0 : Model.X n → Model.X n) univ :=
      ⟨contDiff_const, HasCompactSupport.zero, subset_univ _, fun _ => by simp⟩
    simpa [traceDiv, a] using h _ hz
  have hb : Model.perimeter E ≤ ENNReal.ofReal a := by
    refine iSup_le fun W => iSup_le fun hW => ?_
    simp only [divField_eq_traceDiv]
    exact ENNReal.ofReal_le_ofReal (h W hW)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal ha] at hh
  exact (sub_lt_self _ hε).not_ge hh

theorem FluxBoundary.square_error (hs : FluxBoundary E σ) (he : Model.finitePerimeter E)
    (ht : Model.test V univ) :
    Integrable (fun z => ‖z.2 - V z.1‖ ^ 2) σ ∧
    (∫ z, ‖z.2 - V z.1‖ ^ 2 ∂σ) ≤
      2 * ((Model.perimeter E).toReal - ∫ y in E, traceDiv V y) := by
  let : IsFiniteMeasure σ := ⟨hs.mass.trans_lt he.2⟩
  have hV := ht.2.2.2
  have hi : Integrable (fun z => inner ℝ z.2 (V z.1)) σ := by
    refine (integrable_const (1:ℝ)).mono'
      (continuous_snd.inner (ht.1.continuous.comp continuous_fst)).aestronglyMeasurable ?_
    filter_upwards [hs.unit] with z hz
    exact (norm_inner_le_norm (𝕜 := ℝ) z.2 (V z.1)).trans
      (by rw [hz,one_mul]; exact hV _)
  have hh := ((integrable_const (1:ℝ)).sub hi).const_mul (2:ℝ)
  have hp : ∀ᵐ z ∂σ, ‖z.2 - V z.1‖ ^ 2 ≤ 2 * (1 - inner ℝ z.2 (V z.1)) := by
    filter_upwards [hs.unit] with z hz
    rw [norm_sub_sq_real,hz]
    nlinarith [hV z.1, norm_nonneg (V z.1)]
  have hq : Integrable (fun z => ‖z.2 - V z.1‖ ^ 2) σ := by
    refine hh.mono'
      ((continuous_snd.sub (ht.1.continuous.comp continuous_fst)).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hp] with z hz
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hq,(integral_mono_ae hq hh hp).trans_eq ?_⟩
  rw [hs.gauss V ht.1 ⟨1,hV⟩ (compact_flux_field E ht).2.2,
    integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi, integral_const, Measure.real,
    hs.mass, smul_eq_mul, mul_one]

/-- A single sequence approximates the oriented normal almost everywhere
for every representing flux measure. -/
theorem exists_flux_calibration (he : Model.finitePerimeter E) :
    ∃ W : ℕ → Model.X n → Model.X n, (∀ i, Model.test (W i) univ) ∧
      ∀ τ, FluxBoundary E τ →
        ∀ᵐ z ∂τ, Tendsto (fun i => W i z.1) atTop (𝓝 z.2) := by
  choose W hW hw using
    (fun i : ℕ => exists_flux_test_near E (ε := (1/2:ℝ)^i) (by positivity))
  refine ⟨W,hW,fun τ ht => ?_⟩
  let f (i : ℕ) (z : Model.X n × Model.X n) := ENNReal.ofReal (‖z.2 - W i z.1‖ ^ 2)
  have hf (i) : Measurable (f i) :=
    ((continuous_snd.sub ((hW i).1.continuous.comp continuous_fst)).norm.pow 2).measurable.ennreal_ofReal
  have hh : ∫⁻ z, ∑' i, f i z ∂τ ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
    have hg := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 2
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i : ℕ, 2 * (1/2:ℝ)^i)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hg]
    refine ENNReal.tsum_le_tsum fun i => ?_
    obtain ⟨hi,hb⟩ := ht.square_error he (hW i)
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hw i])
  filter_upwards [ae_lt_top (Measurable.tsum hf) hh] with z hz
  have hl := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (f := fun i => f i z) hz.ne)).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_apply,f,ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),ENNReal.toReal_zero,Real.sqrt_zero,
    norm_sub_rev z.2] using hl

end Crossing.Contact
end
