module

public import Frontier.AlignedMass
public import Frontier.AlignedPairs

@[expose] public section

/-! Paper I §10.1. Global convergence of the translated targets from
product tests on the displacement graph. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {a : Model.X n}
  {ι : Type*} {l : Filter ι} {A E : ι → Set (Model.X n)}
  {T : ι → Model.X n → Model.X n}

/-- Even an arbitrary sequence of transports with small truncated cost
suffices, with no moment bound and no regularity of the targets. -/
theorem translated_symmDiff_tendsto_of_trunc (hn : 1 ≤ n) (hk : Model.body K)
    (hf : ∀ j, volume (A j) ≠ ⊤)
    (he : ∀ j, MeasurableSet (E j)) (hv : ∀ j, volume (E j) = volume K)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (hs : Tendsto (fun j => volume.real (A j \ K)) l (𝓝 0))
    (hc : Tendsto (fun j => ∫ x in A j, min 1 (‖T j x - x - a‖^2)) l (𝓝 0)) :
    Tendsto (fun j => volume (symmDiff (E j) ((fun x => x+a) '' K))) l (𝓝 0) := by
  obtain ⟨p,hpK⟩ := hk.2.2
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpK)
  let r := min (R/2) 1
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨lt_min (half_pos hR) zero_lt_one,min_le_right _ _⟩
  have hb : closedBall p r ⊆ K :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR))).trans hB
  let D := fun j => symmDiff (E j) ((fun x => x+a) '' K)
  have hl : Tendsto (fun j => volume.real (D j)) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ hi => Eventually.of_forall
      (fun _ => hi.trans_le measureReal_nonneg),?_⟩
    intro b hpos
    have hlim := (hs.add hc).const_mul (144 * (n:ℝ)^2 * (volume.real K)^2)
    rw [zero_add,mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds
      (mul_pos (pow_pos hr.1 2) (pow_pos hpos 3)))] with j hj
    by_contra! hbad
    have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hbad 3) (sq_nonneg r)
    exact hj.not_ge (hle.trans (translated_symmDiff_cube_le hn hk hr hb (hf j) (he j)
      (hv j) (ht j) (hp j) a))
  have hlim := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun j => ENNReal.ofReal_toReal ?_)
  exact ne_top_of_le_ne_top (measure_union_lt_top
    ((hv j).trans_lt hk.1.measure_lt_top) (hk.1.image (continuous_id.add_const a)).measure_lt_top).ne
      (measure_mono symmDiff_subset_union)

/-- Equal source mass and compact product tests force the source excess
to vanish as well. The intermediate source sets need not be bodies. -/
theorem DisplacementProductLimit.source_excess (h : DisplacementProductLimit A T l K a)
    (hk : IsCompact K) (hv : ∀ j, volume (A j) = volume K) :
    Tendsto (fun j => volume.real (A j \ K)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hi => Eventually.of_forall
    (fun _ => hi.trans_le measureReal_nonneg),?_⟩
  intro b hb
  obtain ⟨U,hKU,hU,hUf,hsmall⟩ := hk.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hk.measure_ne_top (ENNReal.ofReal_pos.mpr (half_pos hb)).ne'
  have huf' : volume (U \ K) ≠ ⊤ := ne_top_of_le_ne_top hUf.ne (measure_mono sdiff_subset)
  have hs : volume.real (U \ K) < b/2 := by
    have h' := (ENNReal.toReal_lt_toReal huf' ENNReal.ofReal_ne_top).mpr hsmall
    rwa [ENNReal.toReal_ofReal (half_pos hb).le] at h'
  obtain ⟨f,hf,hf0,hfc,hf'⟩ :=
    exists_continuous_one_zero_of_isCompact hk hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
  obtain ⟨g,hg,_,hgc,hg'⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := a)) isClosed_empty
      (by simp)
  have hl := h f g f.continuous hfc g.continuous hgc
  have hkg : (∫ x in K, f x * g a) = volume.real K := by
    calc
      _ = ∫ _x in K, (1:ℝ) := setIntegral_congr_fun hk.measurableSet (by
        intro x hx
        have hf1 : f x = 1 := hf hx
        have hg1 : g a = 1 := hg (mem_singleton a)
        simp [hf1,hg1])
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [hkg] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hb)))] with j hj
  have hfA := (hv j).trans_ne hk.measure_ne_top
  let H := fun x => f x * g (T j x - x)
  have hle : (∫ x in A j, H x) ≤ volume.real (A j ∩ U) := by
    by_cases hi : IntegrableOn H (A j) volume
    · have h1 := (integrableOn_const (C := (1:ℝ)) hfA).indicator hU.measurableSet
      have hh : H ≤ U.indicator (fun _ => (1:ℝ)) := by
        intro x
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          exact (mul_le_of_le_one_left (hg' _).1 (hf' x).2).trans (hg' _).2
        · have he : f x = 0 := hf0 hx
          simp [H,he,hx]
      have hi' := integral_mono hi h1 hh
      rwa [setIntegral_indicator hU.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at hi'
    · rw [integral_undef hi]
      exact measureReal_nonneg
  have hi := measureReal_inter_add_sdiff hk.measurableSet hfA
  have hi' := measureReal_inter_add_sdiff hk.measurableSet
    (ne_top_of_le_ne_top hfA (measure_mono (inter_subset_left (t := U))))
  have hiU : A j ∩ U ∩ K = A j ∩ K := by
    rw [inter_assoc, inter_eq_right.mpr hKU]
  rw [hiU] at hi'
  have hs' : volume.real ((A j ∩ U) \ K) ≤ volume.real (U \ K) :=
    measureReal_mono (sdiff_subset_sdiff_left inter_subset_right) huf'
  rw [show volume.real (A j) = volume.real K from congrArg ENNReal.toReal (hv j)] at hi
  change volume.real K - b/2 < (∫ x in A j, H x) at hj
  linarith only [hs,hs',hi,hi',hj,hle]

/-- After identification of the point mass, the transport hypotheses
alone imply global convergence in measure at that very translate. -/
theorem DisplacementProductLimit.target_tendsto (h : DisplacementProductLimit A T l K a)
    (hn : 1 ≤ n) (hk : Model.body K)
    (he : ∀ j, MeasurableSet (E j)) (hv : ∀ j, volume (E j) = volume K)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j)) :
    Tendsto (fun j => volume (symmDiff (E j) ((fun x => x+a) '' K))) l (𝓝 0) := by
  have hs (j : ι) : volume (A j) = volume K := by
    have h' := congrArg (fun μ : Measure (Model.X n) => μ univ) (hp j)
    simp only [Measure.map_apply_of_aemeasurable (ht j) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter] at h'
    exact h'.trans (hv j)
  exact translated_symmDiff_tendsto_of_trunc hn hk
    (fun j => (hs j).trans_ne hk.1.measure_ne_top) he hv ht hp
    (h.source_excess hk.1 hs) (h.trunc_tendsto hk.1 hs ht)

end Crossing.Contact
end