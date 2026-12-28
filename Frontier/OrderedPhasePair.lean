import Frontier.BVOverlap

/-! Fubini reduction for ordered phase pairs.
No assumption on the volume of the entire complementary phase. -/
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E A B : Set (Model.X n)} {x w : Model.X n} {r a H : ℝ}

theorem ordered_phase_pair
    (hmA : MeasurableSet A) (hA : A ⊆ Eᶜ ∩ ball x r) (hB : B ⊆ E) (hm : MeasurableSet B)
    (hnear : ∀ z ∈ A, ∀ y ∈ B, dist y z < a)
    (horder : ∀ z ∈ A, ∀ y ∈ B, inner ℝ (z - y) w ≤ 0)
    (hH : 0 ≤ H)
    (hg : ∀ h ∈ ball (0 : Model.X n) a, inner ℝ h w ≤ 0 →
      volume.real ((Eᶜ ∩ ball x r) ∩ ((fun z => z-h) ⁻¹' E)) ≤ H) :
    volume.real A * volume.real B ≤ volume.real (ball (0 : Model.X n) a) * H := by
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top
    (measure_mono (hA.trans inter_subset_right))
  obtain ⟨hi,_,heq⟩ := overlap_fubini (r := a) hfin hm
  have hpair : (∫ z in A, volume.real (B ∩ ball z a)) = volume.real A * volume.real B := by
    calc
      _ = ∫ _ in A, volume.real B := by
        apply setIntegral_congr_fun hmA
        intro z hz
        change volume.real (B ∩ ball z a) = volume.real B
        rw [inter_eq_self_of_subset_left (show B ⊆ ball z a from
          fun y hy => mem_ball.mpr (hnear z hz y hy))]
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  rw [← hpair, ← heq, ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on hi (integrableOn_const measure_ball_ne_top) measurableSet_ball
  intro h hh
  let D := (fun z => z-h) ⁻¹' B
  have hD : MeasurableSet D := (measurable_id.sub measurable_const) hm
  change (∫ z in A, D.indicator (fun _ => (1:ℝ)) z) ≤ H
  rw [setIntegral_indicator hD, setIntegral_one_eq_measureReal]
  by_cases hdir : inner ℝ h w ≤ 0
  · refine le_trans (measureReal_mono ?_ ?_) (hg h hh hdir)
    · intro z hz
      exact ⟨hA hz.1, hB hz.2⟩
    · exact ne_top_of_le_ne_top measure_ball_ne_top
        (measure_mono (inter_subset_left.trans inter_subset_right))
  · have hz : A ∩ D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hdir
      simpa only [sub_sub_cancel] using horder z hz.1 (z-h) hz.2
    simpa [hz] using hH

end Crossing.Contact
end
