import Frontier.LayerEveryBody
import Frontier.AECanonicalBoundary

/-! Transport a witness without changing the plan or the translation.
The target can now be any Lebesgue representative of the prescribed volume. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E F K : Set (Model.X n)} {v C : ℝ}
    {g : Model.X n → ℝ} {π : Measure (Model.X n × Model.X n)} {t : Model.X n}

theorem gap_target_congr (h : E =ᵐ[volume] F) : Model.gap g K E = Model.gap g K F := by
  unfold Model.gap Model.correlation Model.coupling
  simp only [perimeter_congr_ae h,Measure.restrict_congr_set h]

theorem LayerWitness.congr_target (hw : LayerWitness g K E C π t)
    (h : E =ᵐ[volume] F) : LayerWitness g K F C π t := by
  have hr : (fun y => y-t) '' E =ᵐ[volume] (fun y => y-t) '' F := by
    rw [image_sub_right,image_sub_right]
    exact (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp h
  have hd := ae_eq_set_symmDiff hr (show K =ᵐ[volume] K from Filter.EventuallyEq.rfl)
  obtain ⟨hπ,ht,hb⟩ := hw
  refine ⟨⟨hπ.1,hπ.2.1,hπ.2.2.trans (Measure.restrict_congr_set h)⟩,ht,?_⟩
  dsimp only at hb ⊢
  rw [reducedSurface_congr_restriction hr,Measure.restrict_congr_set hd,
    Measure.real,measure_congr hd,gap_target_congr h] at hb
  exact hb

theorem UniformLayer.lebesgue_target (h : UniformLayer g K v C)
    (he : NullMeasurableSet E volume) (hp : Model.perimeter E < ⊤)
    (hv : volume E = ENNReal.ofReal v) (hi : IntegrableOn id E) :
    ∃ π t, LayerWitness g K E C π t := by
  have heq := he.toMeasurable_ae_eq
  obtain ⟨π,t,hw⟩ := h (toMeasurable volume E)
    ⟨measurableSet_toMeasurable _ _,(perimeter_congr_ae heq).trans_lt hp⟩
    ((measure_congr heq).trans hv) (hi.congr_set_ae heq)
  exact ⟨π,t,hw.congr_target heq⟩

end Crossing.Contact
end
