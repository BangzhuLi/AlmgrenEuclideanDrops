import Frontier.LocalLoss

/-! A local phase-volume inequality on translation windows. There is
no ambient-volume factor and no global assumption on the second phase. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E J : Set (Model.X n)} {x : Model.X n} {r R a : ℝ}
    {μ : Measure (Model.X n)}

theorem local_phase_loss (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hμ : IsPerimeterMeasure E μ) (hJ : J = E ∨ J = Eᶜ)
    (ha : 0 < a) (hR : r + a < R) {L : ℝ}
    (hL : ∀ y ∈ ball x r, L ≤ volume.real (Jᶜ ∩ ball y a)) :
    volume.real (J ∩ ball x r) * L ≤
      volume.real (ball (0 : Model.X n) a) * (a * μ.real (ball x R)) := by
  have hj : MeasurableSet J := by rcases hJ with rfl|rfl; exact he.1; exact he.1.compl
  let W := J ∩ ball x r
  have hw : MeasurableSet W := hj.inter measurableSet_ball
  have hf : volume W ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right)
  obtain ⟨hi,hh,heq⟩ := overlap_fubini (r := a) hf hj.compl
  have h₀ : (∫ _ in W, L) ≤ ∫ y in W, volume.real (Jᶜ ∩ ball y a) :=
    setIntegral_mono_on (integrableOn_const hf) hh hw fun y hy => hL y hy.2
  rw [setIntegral_const,smul_eq_mul,← heq] at h₀
  refine h₀.trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on hi (integrableOn_const measure_ball_ne_top) measurableSet_ball
  intro h hh'
  have hv : ‖a⁻¹ • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,inv_mul_le_iff₀ ha,mul_one]
    exact (mem_ball_zero_iff.mp hh').le
  have hb := local_bv_loss (x := x) hE he hμ hJ _ hv ha hR
  rw [smul_inv_smul₀ ha.ne'] at hb
  let D := (fun z => z - h) ⁻¹' J
  have hd : MeasurableSet D := (measurable_id.sub measurable_const) hj
  change (∫ z in W, Dᶜ.indicator (fun _ => (1:ℝ)) z) ≤ _
  rw [setIntegral_indicator hd.compl, setIntegral_one_eq_measureReal]
  exact hb

theorem small_phase_volume (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hμ : IsPerimeterMeasure E μ) (hJ : J = E ∨ J = Eᶜ)
    (ha : 0 < a) (hR : r + a < R)
    (hm : volume.real (J ∩ ball x R) ≤ volume.real (ball (0 : Model.X n) a) / 2) :
    volume.real (J ∩ ball x r) ≤ 2 * a * μ.real (ball x R) := by
  have hj : MeasurableSet J := by rcases hJ with rfl|rfl; exact he.1; exact he.1.compl
  let V := volume.real (ball (0 : Model.X n) a)
  have hp : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Model.X n) ha).ne' measure_ball_ne_top
  have hL (y) (hy : y ∈ ball x r) : V/2 ≤ volume.real (Jᶜ ∩ ball y a) := by
    have hh := measureReal_inter_add_sdiff (μ := volume) (t := J) (s := ball y a)
      hj measure_ball_ne_top
    have hs : ball y a ⊆ ball x R :=
      fun z hz => mem_ball.mpr (by linarith [dist_triangle z y x,mem_ball.mp hy,mem_ball.mp hz])
    have hl : volume.real (ball y a ∩ J) ≤ volume.real (J ∩ ball x R) :=
      measureReal_mono (fun z hz => ⟨hz.2,hs hz.1⟩)
        (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right))
    have hb : volume.real (ball y a) = V := by
      unfold V Measure.real
      have heq : (fun z => z + -y) ⁻¹' ball 0 a = ball y a := by
        ext z
        simp [mem_ball,dist_eq_norm,sub_eq_add_neg]
      rw [← heq,(measurePreserving_add_right volume (-y)).measure_preimage
        measurableSet_ball.nullMeasurableSet]
    rw [inter_comm,← Set.sdiff_eq]
    change volume.real (J ∩ ball x R) ≤ V/2 at hm
    linarith
  have h := local_phase_loss hE he hμ hJ ha hR hL
  apply le_of_mul_le_mul_left _ hp
  unfold V at *
  linarith

end Crossing.Contact
end
