import Frontier.BallSelection

/-! Select an intermediate radius with a right shell estimate.
The set may have infinite total volume. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E A : Set (Model.X n)} {x v : Model.X n}
    {r s t c h : ℝ}

theorem small_ball_shell_selection (hn : 1 ≤ n) (hA : MeasurableSet A)
    (x : Model.X n) (hrs : r < s) :
    ∃ t : ℝ, r ≤ t ∧ t < s ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (A ∩ (closedBall x (t+h) \ closedBall x t)) ≤
        4 * volume.real (A ∩ ball x s) / (s-r) * h := by
  let b := (r+s)/2
  let M := volume.real (A ∩ ball x s)
  let F := fun u => volume.real (A ∩ closedBall x u)
  let c := 4*M/(s-r)
  have hrb : r < b := by unfold b; linarith
  have hbs : b < s := by unfold b; linarith
  have hM : 0 ≤ M := measureReal_nonneg
  have hfin : volume (A ∩ ball x s) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hex : ∃ t, r ≤ t ∧ t < b ∧ ∀ h : ℝ, 0 < h → t+h < b → F (t+h) - F t ≤ c*h := by
    have hm (u) (hu : u < s) : F u ≤ M :=
      measureReal_mono (inter_subset_inter_right A (closedBall_subset_ball hu)) hfin
    rcases eq_or_lt_of_le hM with h0|hpos
    · refine ⟨r,le_rfl,hrb,?_⟩
      intro h _ hh
      have hF : 0 ≤ F r := measureReal_nonneg
      have hc : c = 0 := by simp [c,← h0]
      rw [hc,zero_mul]
      linarith only [hm (r+h) (hh.trans hbs),h0,hF]
    have hF : Continuous (fun u => F u - c*u) :=
      (continuous_volumeReal_inter_closedBall hn hA x).sub (continuous_const.mul continuous_id)
    have hr : r ∈ Icc r b := ⟨le_rfl,hrb.le⟩
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ hF.continuousOn
    have ht' : t < b := by
      apply lt_of_le_of_ne ht.2
      intro he
      have hl : F r - c*r ≤ F t - c*t := hmax hr
      have hR : 0 ≤ F r := measureReal_nonneg
      have hu := hm t (ht.2.trans_lt hbs)
      have hc : c*t - c*r = 2*M := by
        have hsr := sub_pos.mpr hrs
        rw [he,← mul_sub]
        unfold b c
        field_simp
        ring
      linarith only [hl,hR,hu,hc,hpos]
    refine ⟨t,ht.1,ht',?_⟩
    intro h hh hth
    have hle : F (t+h) - c*(t+h) ≤ F t - c*t :=
      hmax (show t+h ∈ Icc r b from ⟨ht.1.trans (le_add_of_nonneg_right hh.le),hth.le⟩)
    rw [mul_add] at hle
    linarith only [hle]
  obtain ⟨t,ht,ht',hh⟩ := hex
  refine ⟨t,ht,ht'.trans hbs,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht')] with h hmem
  have hle : t ≤ t+h := le_add_of_nonneg_right hmem.1.le
  have he : A ∩ (closedBall x (t+h) \ closedBall x t) =
      (A ∩ closedBall x (t+h)) \ (A ∩ closedBall x t) := by
    ext y
    exact ⟨fun k => ⟨⟨k.1,k.2.1⟩,fun l => k.2.2 l.2⟩,
      fun k => ⟨k.1.1,k.1.2,fun l => k.2 ⟨k.1.1,l⟩⟩⟩
  rw [he,measureReal_sdiff (inter_subset_inter_right A (closedBall_subset_closedBall hle))
    (hA.inter measurableSet_closedBall)
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne]
  exact hh h hmem.1 (by linarith only [hmem.2])

end Crossing.Contact
end
