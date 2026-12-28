import Frontier.Splice

/-! Align common mass by translation, with no restriction on the sign or
size of the unmatched mass. The two restrictions are unnormalized. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)}

theorem translated_overlap_split (hk : Model.body K) (he : MeasurableSet E)
    (hv : volume E = volume K) (t : Model.X n) :
    let A := K ∩ (fun x => x+t) ⁻¹' E
    let B := K \ A
    let C := E ∩ ((fun x => x+t) '' K)
    let D := E \ C
    MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧ MeasurableSet D ∧
    (volume.restrict A).map (fun x => x+t) = volume.restrict C ∧
    volume A = volume C ∧ volume B = volume D ∧
    volume.restrict A + volume.restrict B = volume.restrict K ∧
    volume.restrict C + volume.restrict D = volume.restrict E ∧
    D = E \ ((fun x => x+t) '' K) := by
  intro A B C D
  have ha : MeasurableSet A :=
    hk.1.measurableSet.inter ((measurable_id.add measurable_const) he)
  have hb : MeasurableSet B := hk.1.measurableSet.diff ha
  have hc : MeasurableSet C :=
    he.inter ((measurableEmbedding_addRight t).measurableSet_image' hk.1.measurableSet)
  have hd : MeasurableSet D := he.diff hc
  have hau : A ⊆ K := inter_subset_left
  have hcu : C ⊆ E := inter_subset_left
  have hpre : A = (fun x => x+t) ⁻¹' C := by
    unfold A C
    rw [preimage_inter,preimage_image_eq _ (add_left_injective _),inter_comm]
  have hT := measurePreserving_add_right (volume : Measure (Model.X n)) t
  have hmap : (volume.restrict A).map (fun x => x+t) = volume.restrict C := by
    rw [hpre,← Measure.restrict_map hT.measurable hc,hT.map_eq]
  have hmass : volume A = volume C := by
    rw [hpre,hT.measure_preimage hc.nullMeasurableSet]
  refine ⟨ha,hb,hc,hd,hmap,hmass,?_,?_,?_,?_⟩
  · have hfA : volume A ≠ ∞ := (lt_of_le_of_lt (measure_mono hau) hk.1.measure_lt_top).ne
    have hfC : volume C ≠ ∞ := hmass.symm.trans_ne hfA
    unfold B D
    rw [measure_sdiff hau ha.nullMeasurableSet hfA,
      measure_sdiff hcu hc.nullMeasurableSet hfC,hv,hmass]
  · rw [← Measure.restrict_union (show Disjoint A B from disjoint_sdiff_right) hb,
      show A ∪ B = K by unfold B; exact union_sdiff_cancel hau]
  · rw [← Measure.restrict_union (show Disjoint C D from disjoint_sdiff_right) hd,
      show C ∪ D = E by unfold D; exact union_sdiff_cancel hcu]
  · unfold D C
    ext y
    simp only [mem_sdiff,mem_inter_iff]
    tauto

end Crossing.Contact
end
