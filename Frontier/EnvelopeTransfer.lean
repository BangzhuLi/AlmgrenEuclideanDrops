module

public import Frontier.UniformSlope
public import Frontier.BoundaryEnvelope
public import Frontier.HausdorffMembership

@[expose] public section

/-! Moving convex envelopes for Paper I §8.3. An affine support can be
transferred across a Hausdorff perturbation by lowering its intercept.
No uniform bound on the derivatives of the support fields is needed. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x z v : Model.X n} {R r ε : ℝ}

/-- Only the local inradius at the base point and a common outer radius
are needed to control a single supporting vector. -/
theorem envelope_support_inball_bound (hk : Model.body K)
    (hK : K ⊆ closedBall 0 R) (hr : 0 < r) (hb : closedBall x r ⊆ K)
    (hv : ∀ y ∈ K, envelope K x + ⟪v,y-x⟫ ≤ envelope K y) :
    ‖v‖ ≤ R^2 / (2*r) := by
  by_cases h : v = 0
  · rw [h,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr h
  have hx := hb (mem_closedBall_self hr.le)
  have hlow : -(R^2)/2 ≤ envelope K x := by
    refine envelope_greatest hk.1 (convexOn_const (-(R^2)/2) hk.2.1) ?_ hx
    intro y hy
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hK hy)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hy' 2]
  let y := x + (r / ‖v‖) • v
  have hy : y ∈ K := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,show y-x = (r / ‖v‖) • v from add_sub_cancel_left _ _,
      norm_smul,Real.norm_of_nonneg (div_pos hr hp).le,div_mul_cancel₀ _ hp.ne']
  have hs := hv y hy
  rw [show y-x = (r / ‖v‖) • v from add_sub_cancel_left _ _,real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [le_div_iff₀ (by positivity : 0 < 2*r)]
  linarith only [hlow,hs,envelope_le hk.1 _ hy,sq_nonneg ‖y‖]

/-- The transfer error is at most `(‖v‖ + R) ε`, with `v` the slope of
one supporting plane. -/
theorem envelope_support_transfer (hk : Model.body K) (hs : Model.body S)
    (hK : K ⊆ closedBall 0 R) (hS : S ⊆ closedBall 0 R)
    (hd : hausdorffDist S K < ε)
    (hv : ∀ y ∈ K, envelope K x + ⟪v,y-x⟫ ≤ envelope K y) (hz : z ∈ S) :
    envelope K x + ⟪v,z-x⟫ - (‖v‖+R)*ε ≤ envelope S z := by
  let f := fun y => envelope K x + ⟪v,y-x⟫ - (‖v‖+R)*ε
  have hc : ConvexOn ℝ S f := by
    refine ⟨hs.2.1,?_⟩
    intro y _ w _ a b _ _ hab
    unfold f
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,smul_eq_mul]
    rw [show b = 1-a by linarith only [hab]]
    exact le_of_eq (by ring)
  refine envelope_greatest hs.1 hc ?_ hz
  intro y hy
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hs.2.2.mono interior_subset)
    (hk.2.2.mono interior_subset) hs.1.isBounded hk.1.isBounded
  obtain ⟨w,hw,hw'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hd hf
  rw [dist_eq_norm] at hw'
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hS hy)
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hK hw)
  have ho : ‖y‖^2 - ‖w‖^2 ≤ ε * (2*R) := by
    rw [sq_sub_sq,mul_comm (‖y‖ + ‖w‖)]
    exact mul_le_mul ((norm_sub_norm_le y w).trans hw'.le)
      (by linarith only [hyR,hwR]) (by positivity) ((norm_nonneg _).trans hw'.le)
  have h1 := (real_inner_le_norm v (y-w)).trans
    (mul_le_mul_of_nonneg_left hw'.le (norm_nonneg v))
  have h2 := hv w hw
  unfold f
  rw [inner_sub_right] at h1 h2 ⊢
  linarith only [h1,h2,envelope_le hk.1 _ hw,ho]

end Crossing.Contact
end