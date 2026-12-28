import Frontier.ReducedKernel

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

theorem weighted_kernel_integrable {f : Model.X n → ℝ} (hf : Continuous f)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hr : 0 < r) (x : Model.X n) :
    Integrable (fun y => f y * localKernel k x r y) volume := by
  have hc : Continuous (localKernel k x r) := by unfold localKernel; fun_prop
  have hcs := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x r) ((localKernel_support hr hs x).trans ball_subset_closedBall)
  exact (hf.mul hc).integrable_of_hasCompactSupport (hcs.mul_left)

/-- The oscillation argument applies equally to density-one and reduced points,
without an almost-everywhere exceptional set. -/
theorem localKernel_weight_limit {f : Model.X n → ℝ} {a : ℝ} (hf : Continuous f)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (ht : Tendsto (fun r : ℝ => ∫ y in E, localKernel k x r y) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r : ℝ => ∫ y in E, f y * localKernel k x r y) (𝓝[>] 0) (𝓝 (f x * a)) := by
  let g := fun r => ∫ y in E, f y * localKernel k x r y
  let b := fun r => f x * ∫ y in E, localKernel k x r y
  have hdiff : Tendsto (fun r => g r - b r) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨d,hd,hc⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds]
      with r hr hrd
    change 0 < r at hr
    have hi := localKernel_integrable hr hk hs x
    have hu := weighted_kernel_integrable hf hk hs hr x
    have hpos (y) : 0 ≤ localKernel k x r y := div_nonneg (hp _) (by positivity)
    have hu' : (∫ y in E, localKernel k x r y) ≤ 1 :=
      (setIntegral_le_integral hi (ae_of_all _ hpos)).trans_eq ((localKernel_integral hr x).trans hm)
    rw [dist_zero_right]
    unfold g b
    rw [← integral_const_mul,← integral_sub hu.integrableOn (hi.const_mul (f x)).integrableOn]
    apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul (ε/2)).integrableOn ?_)
    · rw [integral_const_mul]
      exact (mul_le_of_le_one_right (half_pos hε).le hu').trans_lt (half_lt_self hε)
    refine ae_of_all _ fun y => ?_
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg (hpos y)]
    by_cases hy : localKernel k x r y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_right ?_ (hpos y)
    rw [← dist_eq_norm]
    exact (hc (lt_trans (mem_ball.mp (localKernel_support hr hs x hy)) hrd)).le
  simpa [g,b] using hdiff.add (ht.const_mul (f x))

end Crossing.Contact
end
