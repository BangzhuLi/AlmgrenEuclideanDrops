import Frontier.ChartSeqDeriv

/-! Uniform interior convergence of derivatives for maps whose
derivatives share a Hölder modulus. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r s β M : ℝ}
  {F : ℕ → X → Y} {G : X → Y}

theorem chart_derivative_tendsto (hs : s < r) (hM : 0 ≤ M) (hβ : 0 < β)
    (hf : ∀ i, ∀ z ∈ ball (0:X) r, DifferentiableAt ℝ (F i) z)
    (hg : ∀ z ∈ ball (0:X) r, DifferentiableAt ℝ G z)
    (hlim : TendstoUniformlyOn F G atTop (ball (0:X) r))
    (hm : ∀ i, ∀ x ∈ ball (0:X) r, ∀ y ∈ ball (0:X) r,
      ‖fderiv ℝ (F i) x - fderiv ℝ (F i) y‖ ≤ M * ‖x-y‖ ^ β)
    (hn : ∀ x ∈ ball (0:X) r, ∀ y ∈ ball (0:X) r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * ‖x-y‖ ^ β) :
    TendstoUniformlyOn (fun i => fderiv ℝ (F i)) (fderiv ℝ G) atTop (ball (0:X) s) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε/5
  have hδ : 0 < δ := by unfold δ; positivity
  have hcont : Continuous (fun t : ℝ => M * t^β) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hβ.le))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), M * t^β < δ :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by
      simpa only [Real.zero_rpow hβ.ne',mul_zero] using hδ))
  have ht0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t in 𝓝 (0:ℝ), t < r-s := gt_mem_nhds (sub_pos.mpr hs)
  obtain ⟨t,ht,ht',ht''⟩ := (ht0.and
    ((hsmall.and ht1).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < t at ht
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (δ*t) (mul_pos hδ ht)] with i hi
  intro x hx
  rw [dist_eq_norm]
  have hclose (z) (hz : z ∈ ball (0:X) r) : ‖G z - F i z‖ ≤ δ*t := by
    rw [← dist_eq_norm]
    exact (hi z hz).le
  refine (chart_derivative_estimate ht ht''.le hδ.le hg (hf i) hclose ?_ x hx).trans_lt ?_
  · intro z hz y hy
    have hz' := ball_subset_ball hs.le hz
    rw [mem_closedBall] at hy
    have hy' : y ∈ ball (0:X) r := by
      rw [mem_ball] at hz ⊢
      exact (dist_triangle y z 0).trans_lt (by linarith only [hy,hz,ht''])
    have hbound : M * ‖y-z‖^β ≤ δ := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((dist_eq_norm _ _).symm.trans_le hy) hβ.le)
      hM).trans ht'.le
    exact ⟨(hn y hy' z hz').trans hbound,(hm i y hy' z hz').trans hbound⟩
  · unfold δ; linarith only [hε]

end Crossing.Contact
end