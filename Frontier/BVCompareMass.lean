module

public import Frontier.BVLoss
public import Frontier.BVOverlap

@[expose] public section

/-! Positive local concentration from translation loss by averaging over shifts. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E F J : Set (Model.X n)} {r : ℝ}

theorem overlap_local_bound (hf : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hr : 0 < r) {h : Model.X n} (hh : h ∈ ball 0 r) (hJ : volume J ≠ ⊤) :
    (J ⊆ E → volume.real J - r * (Model.perimeter E).toReal ≤
      ∫ x in J, E.indicator (fun _ => (1 : ℝ)) (x-h)) ∧
    (J ⊆ Eᶜ → (∫ x in J, E.indicator (fun _ => (1 : ℝ)) (x-h)) ≤
      r * (Model.perimeter E).toReal) := by
  let D := (fun x => x-h) ⁻¹' E
  have hd : MeasurableSet D := (measurable_id.sub measurable_const) he.1
  have hv : ‖r⁻¹ • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact (mem_ball_zero_iff.mp hh).le
  have hL := bv_loss hf he _ hv r hr
  rw [smul_inv_smul₀ hr.ne'] at hL
  change volume.real (E \ D) ≤ _ at hL
  have hD : volume D = volume E := by
    simpa only [D,sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Model.X n)) (-h)).measure_preimage
        he.1.nullMeasurableSet
  have eq : (∫ x in J, E.indicator (fun _ => (1 : ℝ)) (x-h)) =
      volume.real (J ∩ D) := by
    change (∫ x in J, D.indicator (fun _ => (1 : ℝ)) x) = _
    rw [setIntegral_indicator hd, setIntegral_one_eq_measureReal]
  rw [eq]
  constructor
  · intro hj
    have hle : volume.real (J \ D) ≤ volume.real (E \ D) :=
      measureReal_mono (sdiff_subset_sdiff_left hj) (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    linarith [measureReal_inter_add_sdiff hd hJ]
  · intro hj
    have hle : volume.real (J ∩ D) ≤ volume.real (D \ E) :=
      measureReal_mono (fun x hx => ⟨hx.2,hj hx.1⟩)
        (ne_top_of_le_ne_top (hD.trans_ne hf) (measure_mono sdiff_subset))
    have htr := measureReal_inter_add_sdiff he.1 (hD.trans_ne hf)
    rw [inter_comm,show volume.real D = volume.real E from congrArg ENNReal.toReal hD] at htr
    linarith [measureReal_inter_add_sdiff hd hf]

theorem local_defect_le (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hF : volume F ≠ ⊤) (hf : Model.finitePerimeter F)
    (hr : 0 < r) (hj : J ⊆ E \ F) (hm : MeasurableSet J)
    (hb : ∀ x ∈ J, volume.real (E ∩ ball x r) ≤
      volume.real (F ∩ ball x r) + volume.real (ball (0 : Model.X n) r) / 2) :
    volume.real J ≤ 2*r*((Model.perimeter E).toReal + (Model.perimeter F).toReal) := by
  let B := ball (0 : Model.X n) r
  have hb0 : volume B ≠ ⊤ := measure_ball_ne_top
  have hb1 : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Model.X n) hr).ne' hb0
  have hjf := ne_top_of_le_ne_top hE (measure_mono (hj.trans sdiff_subset))
  obtain ⟨ie,je,qe⟩ := overlap_fubini (r := r) hjf he.1
  obtain ⟨iF,jF,qF⟩ := overlap_fubini (r := r) hjf hf.1
  have lo : volume.real B * (volume.real J - r * (Model.perimeter E).toReal) ≤
      ∫ x in J, volume.real (E ∩ ball x r) := by
    rw [← qe,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hb0) ie measurableSet_ball fun h hh =>
      (overlap_local_bound hE he hr hh hjf).1 (hj.trans sdiff_subset)
  have hi : (∫ x in J, volume.real (F ∩ ball x r)) ≤
      volume.real B * (r * (Model.perimeter F).toReal) := by
    rw [← qF,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on iF (integrableOn_const hb0) measurableSet_ball fun h hh =>
      (overlap_local_bound hF hf hr hh hjf).2 (fun _ hx => (hj hx).2)
  have hc : IntegrableOn (fun _ => volume.real B / 2) J volume := integrableOn_const hjf
  have hv := setIntegral_mono_on je (jF.add hc) hm hb
  simp only [Pi.add_apply] at hv
  rw [integral_add jF hc,setIntegral_const,smul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ hb1
  linarith

end Crossing.Contact
end
