import Frontier.DensityOne

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

theorem density_one_kernel (he : MeasurableSet E) (hx : x ∈ volumeDensityOne E)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1) (hm : ∫ z, k z = 1) :
    Tendsto (fun r : ℝ => ∫ y in E, localKernel k x r y) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨L,hL⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)).exists_bound_of_continuous hk
  have ht := (density_one_complement he hx).const_mul L
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hi := localKernel_integrable hr hk hs x
  have hsum := (integral_add_compl he hi).trans ((localKernel_integral hr x).trans hm)
  have hsub : (∫ y in E, localKernel k x r y) - 1 = -(∫ y in Eᶜ, localKernel k x r y) := by
    linarith only [hsum]
  have hs' : (∫ y in closedBall x r ∩ Eᶜ, localKernel k x r y) =
      ∫ y in Eᶜ, localKernel k x r y := by
    rw [← Measure.restrict_restrict measurableSet_closedBall]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra hy'
    exact hy (ball_subset_closedBall (localKernel_support hr hs x hy'))
  rw [dist_eq_norm,hsub,norm_neg,← hs']
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono inter_subset_left).trans_lt (isCompact_closedBall x r).measure_lt_top)
    (fun y _ => localKernel_bound hr hL x y)).trans_eq ?_
  ring

end Crossing.Contact
end
