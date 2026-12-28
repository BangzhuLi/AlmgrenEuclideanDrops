import Frontier.FluxMass

/-! Compact sets capture the local variational perimeter from below. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E K O : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {V : Model.X n → Model.X n}

theorem FluxBoundary.local_cut (hs : FluxBoundary E σ)
    (he : Model.finitePerimeter E) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (ht : Model.test V univ) : (∫ x in E, traceDiv V x) ≤
      (Model.perimeterIn E O).toReal + (Model.perimeter E).toReal - (σ.map Prod.fst).real K := by
  let : IsFiniteMeasure σ := ⟨hs.mass.trans_lt he.2⟩
  have hfin := (hs.perimeterIn_le he hO.measurableSet).trans_lt
    (measure_lt_top (σ.map Prod.fst) O)
  obtain ⟨U,hU,hKU,hUO,hUc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨φ,hφ,hφb,hφs,hφk⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hU hK.isClosed hKU
  have hc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rwa [hφs]
  have hsub : tsupport φ ⊆ O := by
    change closure (Function.support φ) ⊆ O
    rwa [hφs]
  have h₁ (x) : φ x ∈ Icc 0 1 := hφb ⟨x,rfl⟩
  let W := fun x => φ x • V x
  have hw : Model.test W O := by
    refine ⟨hφ.smul ht.1,hc.smul_right,(tsupport_smul_subset_left _ _).trans hsub,?_⟩
    intro x
    unfold W
    rw [norm_smul_of_nonneg (h₁ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ x).2).trans (ht.2.2.2 x)
  have hl : (∫ x in E, traceDiv W x) ≤ (Model.perimeterIn E O).toReal := by
    have hlocal : ENNReal.ofReal (∫ x in E, Model.divField W x) ≤ Model.perimeterIn E O :=
      le_iSup_of_le W (le_iSup_of_le hw le_rfl)
    simp only [divField_eq_traceDiv] at hlocal
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hlocal
  let v : fluxFields E := ⟨V,compact_flux_field E ht⟩
  let w : fluxFields E := ⟨W,compact_flux_field E ⟨hw.1,hw.2.1,subset_univ _,hw.2.2.2⟩⟩
  have hu (x) : ‖(V - W) x‖ ≤ 1 := by
    change ‖V x - φ x • V x‖ ≤ 1
    rw [← show (1 - φ x) • V x = V x - φ x • V x by rw [sub_smul,one_smul],
      norm_smul_of_nonneg (sub_nonneg.mpr (h₁ x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (h₁ x).1)).trans (ht.2.2.2 x)
  have hx (x) (hx : x ∈ K) : (V - W) x = 0 := by
    change V x - φ x • V x = 0
    rw [(hφk x).mp hx,one_smul,sub_self]
  have hr := hs.local_pair he hK.measurableSet (V := V - W)
    (v-w).property.1 (v-w).property.2.2 hu hx
  change _ + totalDiv E (v-w) ≤ _ at hr
  rw [map_sub] at hr
  change totalDiv E w ≤ _ at hl
  change totalDiv E v ≤ _
  linarith only [hr,hl]

theorem FluxBoundary.perimeterIn_eq (hs : FluxBoundary E σ)
    (he : Model.finitePerimeter E) (hO : IsOpen O) :
    Model.perimeterIn E O = σ.map Prod.fst O := by
  let : IsFiniteMeasure σ := ⟨hs.mass.trans_lt he.2⟩
  refine le_antisymm (hs.perimeterIn_le he hO.measurableSet) ?_
  rw [hO.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
  have hfin := (hs.perimeterIn_le he hO.measurableSet).trans_lt
    (measure_lt_top (σ.map Prod.fst) O)
  let b := (Model.perimeterIn E O).toReal + (Model.perimeter E).toReal -
    (σ.map Prod.fst).real K
  have hm : (σ.map Prod.fst).real univ = (Model.perimeter E).toReal := by
    rw [Measure.real,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,hs.mass]
  have hb : 0 ≤ b := by
    apply sub_nonneg.mpr
    refine (measureReal_mono (μ := σ.map Prod.fst) (subset_univ K)).trans ?_
    rw [hm]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hP : Model.perimeter E ≤ ENNReal.ofReal b := by
    refine iSup_le fun V => iSup_le fun ht => ?_
    simp only [divField_eq_traceDiv]
    exact ENNReal.ofReal_le_ofReal (hs.local_cut he hO hK hKO ht)
  have hle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP).trans_eq
    (ENNReal.toReal_ofReal hb)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin.ne).mp
  change (σ.map Prod.fst).real K ≤ _
  unfold b at hle
  linarith only [hle]

end Crossing.Contact
end
