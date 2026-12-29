module

public import Frontier.ChordTangent

@[expose] public section

/-! Every normal sampled by a narrow kernel is close to the actual
gradient of the tilted convolution on the boundary. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem signed_sample_upper (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Function.support k ⊆ ball 0 1) (hh : 0 < h)
    (hx : signedSupport K x ≤ r/4) (hb : h ≤ r/4) (hz : k z ≠ 0) :
    signedSupport K (x - h • z) ≤ r/2 := by
  have hz' : ‖z‖ < 1 := by simpa using hs hz
  have ht := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) (x-h • z) x
  rw [NNReal.coe_one,one_mul,Real.norm_eq_abs,show x - h • z - x = -(h • z) by abel,
    norm_neg,norm_smul_of_nonneg hh.le] at ht
  linarith only [(abs_le.mp ht).2,hx,hb,mul_le_of_le_one_right hh.le hz'.le]

theorem tubeLevel_sample_close (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) (hxM : ‖x‖ ≤ M)
    (hsmall : (4/r+M)*h ≤ 1/4) (hz : k z ≠ 0) :
    ‖gradient (signedSupport K) (x-h • z) - gradient (tubeLevel K k h) x‖ ≤ 1/4 := by
  let N := gradient (signedSupport K)
  let Y := gradient (potentialMoll volume k (signedSupport K) h)
  have hy := (signed_moll_collar hn hk hs hh hx).self_of_nhds z hz
  have hx' : -(r/2) < signedSupport K x := by linarith only [hx,hh]
  have hu : ‖N (x-h • z) - N x‖ ≤ (2/r)*h := by
    refine ((signed_collar hn hk hr hroll).2.2 _ hy _ hx').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb : ‖z‖ < 1 := by simpa using hs hz
    rw [show x - h • z - x = -(h • z) by abel,norm_neg,norm_smul_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le hb.le
  have hv : ‖N x - Y x‖ ≤ (2/r)*h := by
    rw [norm_sub_rev]
    exact signed_moll_gradient_bound hn hk hr hroll (hp.of_le (by norm_num)) hs hpos hm hh hx
  have hd := (signed_potentialMoll_smooth hn hk hp hs hpos hm hh).1.differentiable (by norm_num)
  rw [tubeLevel,levelTilt_gradient hd]
  change ‖N (x-h • z) - (Y x + h • x)‖ ≤ 1/4
  rw [show N (x-h • z) - (Y x + h • x) =
    (N (x-h • z)-N x) + (N x - Y x) - h • x by abel]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul_of_nonneg hh.le]
  rw [show (4:ℝ)/r = 2/r + 2/r by ring] at hsmall
  linarith only [hu,hv,hsmall,mul_le_mul_of_nonneg_left hxM hh.le]

end Crossing.Contact
end
