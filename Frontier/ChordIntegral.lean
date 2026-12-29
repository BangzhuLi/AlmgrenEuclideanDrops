module

public import Frontier.ChordSample

@[expose] public section

/-! Transfer a pointwise signed support inequality through the convolution.
The tilt contributes a nonnegative quadratic remainder. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem tubeLevel_integrate_gain (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h)
    (ht : ∀ z, k z ≠ 0 →
      inner ℝ (gradient (signedSupport K) (x-h • z)) (y-x) + a ≤
        signedSupport K (y-h • z) - signedSupport K (x-h • z)) :
    inner ℝ (gradient (tubeLevel K k h) x) (y-x) + a ≤
      tubeLevel K k h y - tubeLevel K k h x := by
  obtain ⟨L,V,hV,hN⟩ := norm_extension_collar hn hk hr hroll
  have he := signed_potentialMoll_smooth hn hk hp hs hpos hm hh
  have hy := (signed_moll_collar hn hk hs hh hx).self_of_nhds
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  let F := potentialMoll volume k (signedSupport K) h
  have hed : gradient F x = ∫ z, k z • V (x - h • z) := by
    unfold F
    rw [he.2.2.2,moll]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : k z = 0
    · rw [hz,zero_smul,zero_smul]
    · rw [hN _ (hy z hz)]
  have hv : Integrable (fun z => k z • V (x - h • z)) volume :=
    (hp.continuous.smul (hV.continuous.comp (continuous_const.sub
      (continuous_id.const_smul h)))).integrable_of_hasCompactSupport hc.smul_right
  have hd (w : Model.X n) : Integrable (fun z => k z * signedSupport K (w-h • z)) volume := by
    have ht := (continuous_signedSupport hn hk).comp
      (continuous_const (y := w) |>.sub (continuous_id.const_smul h))
    exact (hp.continuous.smul ht).integrable_of_hasCompactSupport hc.smul_right
  have h₁ : inner ℝ (gradient F x) (y-x) + a ≤ F y - F x := by
    let T := innerSL ℝ (y-x)
    rw [hed,real_inner_comm]
    change T (∫ z, k z • V (x - h • z)) + a ≤ _
    have ha : a = ∫ z, k z * a := by rw [integral_mul_const,hm,one_mul]
    rw [← T.integral_comp_comm hv,ha,← integral_add (T.integrable_comp hv) (hi.mul_const _)]
    unfold F potentialMoll
    rw [← integral_sub (hd y) (hd x)]
    refine integral_mono ((T.integrable_comp hv).add (hi.mul_const _)) ((hd y).sub (hd x)) ?_
    intro z
    change T (k z • V (x-h • z)) + k z * a ≤
      k z * signedSupport K (y-h • z) - k z * signedSupport K (x-h • z)
    rw [map_smul,smul_eq_mul,← mul_add,← mul_sub]
    by_cases hz : k z = 0
    · simp [hz]
    rw [hN _ (hy z hz)]
    apply mul_le_mul_of_nonneg_left _ (hpos z)
    change inner ℝ (y-x) _ + a ≤ _
    rw [real_inner_comm]
    exact ht z hz
  have hn' := mul_nonneg hh.le (sq_nonneg ‖y-x‖)
  rw [norm_sub_sq_real,real_inner_comm x y] at hn'
  change inner ℝ (gradient (levelTilt F h) x) _ + a ≤ levelTilt F h y - levelTilt F h x
  rw [levelTilt_gradient (he.1.differentiable (by norm_num)),inner_add_left,
    real_inner_smul_left,inner_sub_right x,real_inner_self_eq_norm_sq]
  unfold levelTilt
  linarith only [h₁,hn']

end Crossing.Contact
end
