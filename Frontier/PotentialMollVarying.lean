import Frontier.PotentialMollGerm

/-! Diagonal shrinking-scale limits for a varying sequence of convex extensions.
Neither the global Lipschitz constants nor the onset of local equality
need to be uniform in the point. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {k ψ φ : Model.X n → ℝ} {x : Model.X n}
  {D : Model.X n →L[ℝ] Model.X n} {r d : ℝ}
  {Φ : ℕ → Model.X n → ℝ} {L : ℕ → ℝ≥0} {s : ℕ → ℝ}

/-- The entire mollified function agrees near the center. -/
theorem potentialMoll_germ_of_eqOn_ball (he : EqOn ψ φ (ball x d))
    (hs : Function.support k ⊆ ball 0 1) (hr : 0 < r) (hrd : r < d) :
    potentialMoll volume k ψ r =ᶠ[𝓝 x] potentialMoll volume k φ r := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hrd)] with y hy
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : k z = 0
  · simp only [hz,zero_mul]
  have hz' := mem_ball_zero_iff.mp (hs (show z ∈ Function.support k from hz))
  have h₁ : dist (y-r • z) y ≤ r := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz'.le
  have h₂ : y-r • z ∈ ball x d := mem_ball.mpr (by
    linarith only [h₁,mem_ball.mp hy,dist_triangle (y-r • z) y x])
  exact congrArg (fun t => k z * t) (he h₂)

theorem potentialMoll_varying_limit
    (he : ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn ψ (Φ i) U)
    (hd : HessianAt ψ D x)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    Tendsto (fun i => gradient (potentialMoll volume k (Φ i) (s i)) x)
        atTop (𝓝 (gradient ψ x)) ∧
      Tendsto (fun i => fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) x)
        atTop (𝓝 D) := by
  obtain ⟨U,hU,h⟩ := he
  obtain ⟨d,hd₀,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨j,hj⟩ := h.exists
  obtain ⟨h₁,h₂⟩ := potentialMoll_germ_limit (hj.eventuallyEq_of_mem hU) hd
    (hl j) (hc j) hk hs hp hm
  have hr₀ : Tendsto s atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  have hg : ∀ᶠ i in atTop,
      gradient (potentialMoll volume k (Φ j) (s i)) =ᶠ[𝓝 x]
        gradient (potentialMoll volume k (Φ i) (s i)) := by
    filter_upwards [h,hr.eventually self_mem_nhdsWithin,
      hr₀.eventually (gt_mem_nhds hd₀)] with i hi hi₀ hi'
    have hsame : EqOn (Φ j) (Φ i) (ball x d) := (hj.symm.trans hi).mono hball
    exact gradient_germ_eq (potentialMoll_germ_of_eqOn_ball hsame hs hi₀ hi')
  exact ⟨(h₁.comp hr).congr' (hg.mono fun _ hy => hy.eq_of_nhds),
    (h₂.comp hr).congr' (hg.mono fun _ hy => hy.fderiv_eq)⟩

end Crossing.Contact
end
