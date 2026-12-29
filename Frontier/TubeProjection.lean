module

public import Frontier.TubeMoll

@[expose] public section

/-! Uniform directional estimates for the Hessian of a smoothed signed
support function. The unit normal varies by at most 2h/r across the kernel. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {r h : ℝ}
    {k : Model.X n → ℝ} {x : Model.X n}

private theorem signed_sample_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hs : Function.support k ⊆ ball 0 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) {z : Model.X n} (hz : k z ≠ 0) :
    let N := gradient (signedSupport K)
    ‖N (x - h • z) - N x‖ ≤ (2/r)*h := by
  intro N
  have hy := (signed_moll_collar hn hk hs hh hx).self_of_nhds z hz
  have hx' : -(r/2) < signedSupport K x := by linarith only [hx,hh]
  refine ((signed_collar hn hk hr hroll).2.2 _ hy _ hx').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : ‖z‖ < 1 := by simpa using hs hz
  rw [show x - h • z - x = -(h • z) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hh.le]
  simpa using (mul_lt_mul_of_pos_left hb hh).le

/-- Hessian correction for projection onto a hyperplane with normal u.
For the original normal the derivative takes values in its perpendicular
space. No differentiability of the original normal at x is assumed. -/
theorem signed_moll_project (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) {u : Model.X n} (hu : ‖u‖ = 1) :
    let N := gradient (signedSupport K)
    let Y := gradient (potentialMoll volume k (signedSupport K) h)
    |inner ℝ u (fderiv ℝ Y x u)| ≤ (‖u - N x‖ + (2/r)*h) * (2/r) := by
  intro N Y
  let U := {y | -(r/2) < signedSupport K y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  have hl : LipschitzOnWith (Real.toNNReal (2/r)) N U := by
    rw [lipschitzOnWith_iff_norm_sub_le,Real.coe_toNNReal _ (by positivity)]
    exact (signed_collar hn hk hr hroll).2.2
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  let T : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Model.X n) u)
  let B := (‖u - N x‖ + (2/r)*h) * (2/r)
  obtain ⟨hint,hd⟩ := signed_moll_hessian hn hk hr hroll hp hs hpos hm hh hx
  change |T (fderiv ℝ (gradient (potentialMoll volume k (signedSupport K) h)) x)| ≤ B
  rw [hd.fderiv,← T.integral_comp_comm hint,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, k z * B := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      refine Eventually.of_forall fun z => ?_
      rw [map_smul,norm_smul,Real.norm_of_nonneg (hpos z)]
      by_cases hz : k z = 0
      · rw [hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hpos z)
      let y := x - h • z
      have hy : y ∈ U := (signed_moll_collar hn hk hs hh hx).self_of_nhds z hz
      have hder : ‖fderiv ℝ N y‖ ≤ 2/r := by
        have hle := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hy) hl
        rwa [Real.coe_toNNReal _ (by positivity)] at hle
      have hunit : ∀ᶠ w in 𝓝 y, ‖N w‖ = 1 :=
        (hU.eventually_mem hy).mono fun w hw => ((signed_collar hn hk hr hroll).2.1 w hw).1
      have hzero : inner ℝ (N y) (fderiv ℝ N y u) = 0 := by
        by_cases hd' : DifferentiableAt ℝ N y
        · exact unit_derivative_tangent hd'.hasFDerivAt hunit u
        · rw [fderiv_zero_of_not_differentiableAt hd']
          simp
      have hdist : ‖u - N y‖ ≤ ‖u - N x‖ + (2/r)*h := by
        refine (norm_sub_le_norm_sub_add_norm_sub u (N x) (N y)).trans (add_le_add le_rfl ?_)
        rw [norm_sub_rev]
        exact signed_sample_bound hn hk hr hroll hs hh hx hz
      have hv := (fderiv ℝ N y).le_of_opNorm_le hder u
      rw [hu,mul_one] at hv
      change ‖inner ℝ u (fderiv ℝ N y u)‖ ≤ B
      rw [Real.norm_eq_abs,show inner ℝ u (fderiv ℝ N y u) =
        inner ℝ (u - N y) (fderiv ℝ N y u) by rw [inner_sub_left,hzero,sub_zero]]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hdist hv (norm_nonneg _) (by positivity))
    _ = _ := by rw [integral_mul_const,hm,one_mul]

/-- Uniform control of the smoothed gradient throughout the collar. -/
theorem signed_moll_gradient_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) :
    ‖gradient (potentialMoll volume k (signedSupport K) h) x -
        gradient (signedSupport K) x‖ ≤ (2/r) * h := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨B,V,hV,hN⟩ := norm_extension_collar hn hk hr hroll
  have hx' : -(r/2) < signedSupport K x := by linarith only [hx,hh]
  have hy := (signed_moll_collar hn hk hs hh hx).self_of_nhds
  have he := (smooth_potential_moll (signedSupport_lipschitz hn hk)
    (signedSupport_convex hn hk) hp hs hpos hm hh).2.2.2
  have he' : gradient (potentialMoll volume k (signedSupport K) h) x =
      ∫ z, k z • V (x - h • z) := by
    rw [he,moll]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : k z = 0
    · rw [hz,zero_smul,zero_smul]
    · rw [hN _ (hy z hz)]
  have h₁ : Integrable (fun z => k z • V (x - h • z)) volume :=
    (hp.continuous.smul (hV.continuous.comp (continuous_const.sub
      (continuous_id.const_smul h)))).integrable_of_hasCompactSupport hc.smul_right
  have h₂ : Integrable (fun z => k z • V x) volume := hi.smul_const _
  have h₃ : gradient (signedSupport K) x = ∫ z, k z • V x := by
    rw [integral_smul_const,hm,one_smul,hN _ hx']
  rw [he',h₃,← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ z, k z * ((2/r) * h) := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      refine Eventually.of_forall fun z => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hpos z)]
      by_cases hz : k z = 0
      · rw [hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hpos z)
      rw [hN _ (hy z hz),hN _ hx']
      exact signed_sample_bound hn hk hr hroll hs hh hx hz
    _ = _ := by rw [integral_mul_const,hm,one_mul]

end Crossing.Contact
end
