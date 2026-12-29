module

public import Frontier.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K V : Set (Model.X n)} {E : ℕ → Set (Model.X n)}
  {g : Model.X n → ℝ}

/-- Each fixed variational test has an integrable divergence throughout
the ambient space. No common bound on the competitors is used. -/
theorem integrable_divField_test {Z : Model.X n → Model.X n} (ht : Model.test Z V) :
    Integrable (Model.divField Z) := by
  let T : (Model.X n →L[ℝ] Model.X n) → ℝ := fun D =>
    ∑ i : Fin n, (D (EuclideanSpace.single i 1)) i
  have hT : Continuous T := continuous_finsetSum _ fun i _ =>
    (EuclideanSpace.proj i).continuous.comp
      (continuous_id.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
  have h0 : T 0 = 0 := by simp [T]
  exact (hT.comp (ht.1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    ((ht.2.1.fderiv ℝ).comp_left h0)

private theorem test_limit_of_ae (hk : MeasurableSet K) (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K)
    {f : Model.X n → ℝ} (hf : Integrable f) :
    Tendsto (fun j => ∫ x in E j, f x) atTop (𝓝 (∫ x in K, f x)) := by
  simp_rw [← integral_indicator (he _), ← integral_indicator hk]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun j => (hf.indicator (he j)).aestronglyMeasurable) hf.norm
    (fun j => Eventually.of_forall fun x => norm_indicator_le_norm_self f x) ?_
  filter_upwards [hae] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with j hj
  by_cases h : x ∈ K
  · rw [indicator_of_mem h,indicator_of_mem (hj.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt hj.mp h)]

private theorem perimeterIn_le_liminf_of_test
    (ht : ∀ Z, Model.test Z V → Tendsto (fun j => ∫ x in E j, Model.divField Z x)
      atTop (𝓝 (∫ x in K, Model.divField Z x))) :
    Model.perimeterIn K V ≤ liminf (fun j => Model.perimeterIn (E j) V) atTop := by
  unfold Model.perimeterIn
  refine iSup_le fun Z => iSup_le fun hZ => ?_
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (ht Z hZ)
  refine hlim.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))
  exact le_iSup_of_le Z (le_iSup_of_le hZ le_rfl)

/-- Lower semicontinuity of the variational perimeter, local or global,
under almost-everywhere convergence of characteristic functions. -/
theorem perimeterIn_le_liminf_of_ae (V : Set (Model.X n))
    (hk : MeasurableSet K) (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K) :
    Model.perimeterIn K V ≤ liminf (fun j => Model.perimeterIn (E j) V) atTop :=
  perimeterIn_le_liminf_of_test fun _ hz =>
    test_limit_of_ae hk he hae (integrable_divField_test hz)

theorem perimeter_le_liminf_of_ae (hk : MeasurableSet K) (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K) :
    Model.perimeter K ≤ liminf (fun j => Model.perimeter (E j)) atTop :=
  perimeterIn_le_liminf_of_ae univ hk he hae

/-- Fatou for a nonnegative Borel cost on varying sets. -/
theorem cost_le_liminf_of_ae (hk : MeasurableSet K) (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K)
    {w : Model.X n → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in K, w x) ≤ liminf (fun j => ∫⁻ x in E j, w x) atTop := by
  simp_rw [← lintegral_indicator (he _), ← lintegral_indicator hk]
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le (fun j => hw.indicator (he j)))
  apply lintegral_congr_ae
  filter_upwards [hae] with x hx
  have ht : Tendsto (fun j => (E j).indicator w x) atTop (𝓝 (K.indicator w x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with j hj
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem (hj.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt hj.mp h)]
  exact ht.liminf_eq.symm

private theorem coe_le_liminf {a : ℝ≥0∞} {b : ℕ → ℝ≥0∞} (h : a ≤ liminf b atTop) :
    (a : EReal) ≤ liminf (fun j => (b j : EReal)) atTop :=
  (EReal.coe_ennreal_strictMono.monotone h).trans_eq
    (EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt
      b continuous_coe_ennreal_ereal.continuousAt)

/-- Energy lower semicontinuity when the volumes converge to a finite
limit. Both the perimeters and the potential terms may take value infinity.
The formula uses exactly the shift in Model.energy. -/
theorem energy_le_liminf_of_ae (hk : MeasurableSet K) (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K)
    (hv : volume K ≠ ⊤) (hvol : Tendsto (fun j => volume (E j)) atTop (𝓝 (volume K)))
    (hg : Measurable g) :
    Model.energy g K ≤ liminf (fun j => Model.energy g (E j)) atTop := by
  let c := sInf (range g)
  let w := fun x => ENNReal.ofReal (g x - c)
  have hw : Measurable w := (hg.sub measurable_const).ennreal_ofReal
  have hP := coe_le_liminf (perimeter_le_liminf_of_ae hk he hae)
  have hF := coe_le_liminf (cost_le_liminf_of_ae hk he hae hw)
  have ht : Tendsto (fun j => ((c * (volume (E j)).toReal : ℝ) : EReal)) atTop
      (𝓝 ((c * (volume K).toReal : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (((ENNReal.tendsto_toReal hv).comp hvol).const_mul c)
  have hPF := (add_le_add hP hF).trans EReal.le_liminf_add
  exact (add_le_add hPF ht.liminf_eq.ge).trans EReal.le_liminf_add

/-- The fixed-mass form used for convex minimizing sequences. -/
theorem energy_le_liminf_of_ae_eq_volume (hk : MeasurableSet K)
    (he : ∀ j, MeasurableSet (E j))
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K)
    (hv : volume K ≠ ⊤) (hvol : ∀ j, volume (E j) = volume K)
    (hg : Continuous g) :
    Model.energy g K ≤ liminf (fun j => Model.energy g (E j)) atTop :=
  energy_le_liminf_of_ae hk he hae hv
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hvol j).symm)) hg.measurable

end Crossing.Contact
end
