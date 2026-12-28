import Frontier.CenteredSplit

/-! Exact translated overlap and an arbitrary plan on its complement. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E A B C D : Set (Model.X n)}
  {μ ν : Measure (Model.X n × Model.X n)}

theorem coupling_add_of_restrict_add
    (ha : volume.restrict A + volume.restrict B = volume.restrict K)
    (hc : volume.restrict C + volume.restrict D = volume.restrict E)
    (hm : Model.coupling A C μ) (hn : Model.coupling B D ν) :
    Model.coupling K E (μ+ν) := by
  let _ := hm.1
  let _ := hn.1
  refine ⟨inferInstance,?_,?_⟩
  · rw [Measure.map_add _ _ measurable_fst,hm.2.1,hn.2.1,ha]
  · rw [Measure.map_add _ _ measurable_snd,hm.2.2,hn.2.2,hc]

theorem translated_common_plan (ha : volume A < ∞) (t : Model.X n)
    (hmap : (volume.restrict A).map (fun x => x+t) = volume.restrict C) :
    ∃ μ, Model.coupling A C μ ∧ ∀ᵐ z ∂μ, z.2 = z.1 + t := by
  let H := fun x : Model.X n => (x,x+t)
  have hH : Measurable H := measurable_id.prodMk (measurable_id.add measurable_const)
  let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr ha.ne
  refine ⟨(volume.restrict A).map H,⟨inferInstance,?_,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst hH]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hH]
    exact hmap
  · exact ae_map_iff hH.aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_fst.add measurable_const)) |>.mpr (Eventually.of_forall fun _ => rfl)

theorem translated_overlap_plan (hk : Model.body K) (he : MeasurableSet E)
    (hv : volume E = volume K) (t : Model.X n) :
    let A := K ∩ (fun x => x+t) ⁻¹' E
    let B := K \ A
    let C := E ∩ ((fun x => x+t) '' K)
    let D := E \ ((fun x => x+t) '' K)
    ∃ μ ν, Model.coupling A C μ ∧ Model.coupling B D ν ∧
      Model.coupling K E (μ+ν) ∧ ∀ᵐ z ∂μ, z.2 = z.1 + t := by
  intro A B C D
  obtain ⟨_,_,_,_,hmap,_,hm,ha,hc,hD⟩ := translated_overlap_split hk he hv t
  have hA : volume A < ∞ := (measure_mono inter_subset_left).trans_lt hk.1.measure_lt_top
  have hB : volume B < ∞ := (measure_mono sdiff_subset).trans_lt hk.1.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.ne
  obtain ⟨μ,hμ,ht⟩ := translated_common_plan hA t hmap
  have hvol : (volume.restrict D) univ = (volume.restrict B) univ := by
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ]
    exact (hm.trans (congrArg volume hD)).symm
  obtain ⟨ν,hν,h₁,h₂⟩ := coupling_of_equal_finite_mass _ _ hvol
  have hν' : Model.coupling B D ν := ⟨hν,h₁,h₂⟩
  have hc' : volume.restrict C + volume.restrict D = volume.restrict E := by
    rw [hD] at hc
    exact hc
  exact ⟨μ,ν,hμ,hν',coupling_add_of_restrict_add ha hc' hμ hν',ht⟩

end Crossing.Contact
end
