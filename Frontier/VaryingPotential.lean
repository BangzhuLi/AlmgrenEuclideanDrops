import Frontier.PotLocal
import Frontier.UniformSupport

/-! Centered smoothing in Paper I, Section 6. Index the denominator
by j+1 so the scale is positive at every index. -/
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k g : Model.X n → ℝ}

def dropScale (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem dropScale_pos (j : ℕ) : 0 < dropScale j := by
  unfold dropScale
  positivity

def dropApprox (k g : Model.X n → ℝ) (j : ℕ) : Model.X n → ℝ :=
  levelTilt (potentialMoll volume k g (dropScale j)) (2*dropScale j)

theorem dropApprox_apply (k g : Model.X n → ℝ) (j : ℕ) (x : Model.X n) :
    dropApprox k g j x = potentialMoll volume k g (dropScale j) x + dropScale j * ‖x‖^2 := by
  unfold dropApprox levelTilt
  ring

theorem dropApprox_uniform (hg : ConvexOn ℝ univ g)
    (hk : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1) (hp : ∀ z, 0 ≤ k z)
    (j : ℕ) : Model.uniform (dropApprox k g j) (2*dropScale j) := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hr := dropScale_pos j
  have h : ContDiff ℝ ∞ (potentialMoll volume k g (dropScale j)) :=
    potentialMoll_smooth hg.locallyLipschitz.continuous hk hc hr.ne'
  exact ⟨by positivity, levelTilt_smooth h _,
    levelTilt_hessian (h.of_le (by norm_num)) (potentialMoll_convex hg hk.continuous hc hp _) _⟩

theorem dropApprox_ge (hg : ConvexOn ℝ univ g)
    (hk : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1) (hp : ∀ z, 0 ≤ k z)
    (hm : (∫ z, k z) = 1) (he : ∀ z, k (-z) = k z) (j : ℕ) (x : Model.X n) :
    g x + dropScale j * ‖x‖^2 ≤ dropApprox k g j x := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  rw [dropApprox_apply]
  exact add_le_add (le_potentialMoll_even hg hk.continuous hc hp hm he _ _) le_rfl

theorem dropApprox_converges (hg : ConvexOn ℝ univ g)
    (hk : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1) (hp : ∀ z, 0 ≤ k z)
    (hm : (∫ z, k z) = 1) (B : ℝ) :
    TendstoUniformlyOn (dropApprox k g) g atTop (closedBall 0 B) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := potentialMoll_uniform_ball hg.locallyLipschitz.continuous B (half_pos hε)
  have ht : Tendsto dropScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun j => dropScale j * B^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (B^2)
  filter_upwards [ht.eventually (gt_mem_nhds hδ), ht'.eventually (gt_mem_nhds (half_pos hε))]
    with j hj hsmall
  intro x hx
  have h₁ := hu _ (dropScale_pos j) hj k hk.continuous hs hp hm x hx
  have h₂ : dropScale j * ‖x‖^2 < ε/2 := by
    have ha : ‖x‖ ≤ B := by simpa using hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg x) ha 2) (dropScale_pos j).le) hsmall
  have h₃ := mul_nonneg (dropScale_pos j).le (sq_nonneg ‖x‖)
  rw [Real.dist_eq,dropApprox_apply]
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2],
    by linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]⟩

end Crossing.Contact
end
