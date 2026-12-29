module

public import Frontier.TranslateMixture
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! Paper I §10.1. Push a product law forward by addition, identify the
density by Fubini and translation invariance, then test on compact sets. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K F D : Set (Model.X n)} {μ : Measure (Model.X n)}

/-- The convolution density of a translated source under any finite
displacement law, without a compact support or mass-one assumption. -/
theorem translate_mixture_withDensity [IsFiniteMeasure μ] (hk : MeasurableSet K) :
    ((volume.restrict K).prod μ).map (fun z => z.1 + z.2) =
      volume.withDensity (fun y => μ {u | y-u ∈ K}) := by
  ext B hB
  let S := {z : Model.X n × Model.X n | z.1 ∈ B ∧ z.1-z.2 ∈ K}
  have hS : MeasurableSet S := (measurable_fst hB).inter ((measurable_fst.sub measurable_snd) hk)
  have ha : Measurable (fun z : Model.X n × Model.X n => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  rw [map_apply ha hB, prod_apply_symm (ha hB), withDensity_apply _ hB]
  calc
    _ = ((volume : Measure (Model.X n)).prod μ) S := by
      rw [prod_apply_symm hS]
      refine lintegral_congr fun u => ?_
      change volume.restrict K ((fun x => x+u) ⁻¹' B) =
        volume ((fun y => (y,u)) ⁻¹' S)
      have hu : MeasurableSet ((fun x => x+u) ⁻¹' B) :=
        (show Measurable (fun x => x+u) by fun_prop) hB
      have hv : MeasurableSet ((fun y => (y,u)) ⁻¹' S) :=
        (show Measurable (fun y => (y,u)) by fun_prop) hS
      rw [restrict_apply hu,
        ← (measurePreserving_add_right volume u).measure_preimage
          hv.nullMeasurableSet]
      congr 1
      ext x
      simp [S]
    _ = _ := by
      rw [prod_apply hS, ← lintegral_indicator hB]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        congr 1
        ext u
        simp [S,hy]
      · rw [indicator_of_notMem hy]
        have h : Prod.mk y ⁻¹' S = ∅ := by ext u; simp [S,hy]
        rw [h,measure_empty]

/-- Equality of target measures determines the convolution pointwise
almost everywhere with respect to ambient volume. -/
theorem translate_mixture_density [IsFiniteMeasure μ] (hk : MeasurableSet K)
    (hf : MeasurableSet F)
    (h : ((volume.restrict K).prod μ).map (fun z => z.1 + z.2) = volume.restrict F) :
    ∀ᵐ y ∂volume, μ {u | y-u ∈ K} = F.indicator (fun _ => (1:ℝ≥0∞)) y := by
  have hd : Measurable (fun y => μ {u | y-u ∈ K}) :=
    measurable_measure_prodMk_left (ν := μ) (s := {z : Model.X n × Model.X n | z.1-z.2 ∈ K})
      ((measurable_fst.sub measurable_snd) hk)
  refine (withDensity_eq_iff_of_sigmaFinite hd.aemeasurable
    (measurable_const.indicator hf).aemeasurable).mp ?_
  rw [← translate_mixture_withDensity hk, h]
  exact (withDensity_indicator_one hf).symm

variable {ι : Type*} {l : Filter ι} {A E : ι → Set (Model.X n)}
  {T : ι → Model.X n → Model.X n}

/-- Local L¹ convergence of characteristic functions suffices for all
compactly supported continuous target tests. -/
theorem target_test_of_local_symmDiff
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    {f : Model.X n → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∫ y in E j, f y) l (𝓝 (∫ y in F, f y)) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc
  have hi : Integrable f volume := hc.integrable_of_hasCompactSupport hs
  let U := fun j => symmDiff (E j) F ∩ tsupport f
  have ht : Tendsto (fun j => volume.real (U j)) l (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hl _ hs.isCompact)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (g := fun j => B * volume.real (U j)) ?_ ?_)
  · intro j
    have hm : MeasurableSet (U j) := ((he j).symmDiff hf).inter hs.isCompact.measurableSet
    have hu : volume (U j) < ∞ :=
      (measure_mono inter_subset_right).trans_lt hs.isCompact.measure_lt_top
    have hj : Integrable ((U j).indicator (fun _ => B)) volume :=
      (integrable_indicator_iff hm).mpr (integrableOn_const hu.ne)
    rw [← integral_indicator (he j), ← integral_indicator hf,
      ← integral_sub (hi.indicator (he j)) (hi.indicator hf)]
    calc
      _ ≤ ∫ y, (U j).indicator (fun _ => B) y := by
        apply norm_integral_le_of_norm_le hj
        refine Eventually.of_forall fun y => ?_
        have hz : |f y| ≤ B := by simpa only [Real.norm_eq_abs] using hB y
        have hny : y ∉ tsupport f → f y = 0 :=
          fun hy => (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
        by_cases hy : y ∈ tsupport f
        · by_cases h1 : y ∈ E j <;> by_cases h2 : y ∈ F <;>
            simp [U,mem_symmDiff,h1,h2,hy,hz]
        · simp [U,hy,hny hy,indicator]
      _ = _ := by rw [integral_indicator hm, setIntegral_const,smul_eq_mul,mul_comm]
  · simpa only [mul_zero] using ht.const_mul B

/-- The first-coordinate cutoff makes each test of x+u compactly
supported on the product, even when the displacement is unbounded. -/
theorem displacement_target_map_of_joint [l.NeBot] [IsFiniteMeasure μ]
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) l
        (𝓝 (∫ z, G z ∂(volume.restrict K).prod μ))) :
    ((volume.restrict K).prod μ).map (fun z => z.1 + z.2) = volume.restrict F := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hc : Continuous (fun y => f y) := by fun_prop
  obtain ⟨χ,hχ,_,hχc,_⟩ :=
    exists_continuous_one_zero_of_isCompact (hd.union hk) isClosed_empty (by simp)
  let G := fun z : Model.X n × Model.X n => χ z.1 * f (z.1 + z.2)
  have hG : Continuous G := χ.continuous.comp continuous_fst |>.mul
    (hc.comp (continuous_fst.add continuous_snd))
  have hGc : HasCompactSupport G := by
    let L := fun z : Model.X n × Model.X n => (z.1,z.2-z.1)
    have hL : Continuous L := by unfold L; fun_prop
    apply HasCompactSupport.intro ((hχc.isCompact.prod f.hasCompactSupport.isCompact).image hL)
    rintro ⟨x,u⟩ hz
    change χ x * f (x+u) = 0
    by_cases hx : x ∈ tsupport χ
    · have hy : x+u ∉ tsupport f := by
        intro hu
        apply hz
        exact ⟨(x,x+u),⟨hx,hu⟩,by simp [L]⟩
      simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]
  have h₁ (j) : (∫ x in A j, G (x,T j x - x)) = ∫ y in E j, f y := by
    rw [← hp j,integral_map (ht j) hc.aestronglyMeasurable]
    refine integral_congr_ae ?_
    have hx : ∀ᵐ x ∂volume.restrict (A j), x ∈ D :=
      ae_mono (restrict_mono (ha j) le_rfl) (ae_restrict_mem hd.measurableSet)
    filter_upwards [hx] with x hx'
    have hχ' : χ x = 1 := hχ (Or.inl hx')
    simp [G,hχ']
  have h₂ : (∫ z, G z ∂(volume.restrict K).prod μ) =
      ∫ y, f y ∂((volume.restrict K).prod μ).map (fun z => z.1 + z.2) := by
    rw [integral_map (show Measurable
      (fun z : Model.X n × Model.X n => z.1 + z.2) by fun_prop).aemeasurable
        hc.aestronglyMeasurable]
    refine integral_congr_ae ?_
    have hs : ∀ᵐ z ∂(volume.restrict K).prod μ, z.1 ∈ K := by
      rw [ae_prod_iff_ae_ae (measurable_fst hk.measurableSet)]
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      exact Eventually.of_forall fun _ => hx
    filter_upwards [hs] with z hz
    have hχ' : χ z.1 = 1 := hχ (Or.inr hz)
    simp [G,hχ']
  have hlim := hj G hG hGc
  simp_rw [h₁,h₂] at hlim
  exact tendsto_nhds_unique hlim (target_test_of_local_symmDiff he hf hl hc f.hasCompactSupport)

/-- The local target is the convolution of the limiting source and
the displacement law, even before any proof of tightness. -/
theorem displacement_density_of_joint [l.NeBot] [IsFiniteMeasure μ]
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) l
        (𝓝 (∫ z, G z ∂(volume.restrict K).prod μ))) :
    ∀ᵐ y ∂volume, μ {u | y-u ∈ K} = F.indicator (fun _ => (1:ℝ≥0∞)) y :=
  translate_mixture_density hk.measurableSet hf
    (displacement_target_map_of_joint hk hd ha ht hp he hf hl hj)

/-- Nonvanishing of the local target rules out any loss of mass and
forces the joint displacement law to be a single translation. -/
theorem displacement_dirac_of_joint [l.NeBot] (hm : μ univ ≤ 1)
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) l
        (𝓝 (∫ z, G z ∂(volume.restrict K).prod μ)))
    (hkpos : 0 < volume.real K) (hfpos : 0 < volume F) :
    ∃ u, μ = Measure.dirac u ∧ F =ᵐ[volume] ((fun x => x+u) '' K) := by
  have : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  exact translate_mixture_dirac hk hkpos hf hfpos hm
    (displacement_density_of_joint hk hd ha ht hp he hf hl hj)


end Crossing.Contact
end
