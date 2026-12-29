module

public import Frontier.PlaneLipschitz

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact


/-- A second-order zero at the chart center propagates under a growth
condition involving the heights at opposite points. The condition can
be imposed in any dimension. -/
theorem local_zero_of_hessian_pair_bound
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {U : T → ℝ} {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (h0 : U 0 = 0)
    (hg0 : gradient U 0 = 0)
    (hd : ∀ x ∈ ball 0 R, DifferentiableAt ℝ U x)
    (hg : ∀ x ∈ ball 0 R, DifferentiableAt ℝ (gradient U) x)
    (hb : ∀ x ∈ ball 0 R, ‖fderiv ℝ (gradient U) x‖ ≤ C * (|U x| + |U (-x)|)) :
    ∃ s : ℝ, 0 < s ∧ s < R ∧ ∀ x ∈ ball 0 s, U x = 0 := by
  have ht : Tendsto (fun t : ℝ => 2*C*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun t : ℝ => 2*C*t^2)).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ha : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < R ∧ 2*C*s^2 < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
      ht.eventually (gt_mem_nhds zero_lt_one)] with s hs hr h using ⟨hs,hr,h⟩
  obtain ⟨s,hs,hR',hsmall⟩ := ha.exists
  let S := closedBall (0 : T) s
  have hsub : S ⊆ ball (0 : T) R := closedBall_subset_ball hR'
  have hz : (0:T) ∈ S := mem_closedBall_self hs.le
  have hsC : ContinuousOn (fun x => |U x|) S :=
    (show ContinuousOn U S from fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt).abs
  obtain ⟨z,hz',hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0,hz⟩ hsC
  let M := |U z|
  have hm : 0 ≤ M := abs_nonneg _
  have hb' (x : T) (hx : x ∈ S) : ‖fderiv ℝ (gradient U) x‖ ≤ 2*C*M := by
    have hx' : -x ∈ S := by simpa [S,mem_closedBall] using hx
    refine (hb x (hsub hx)).trans ?_
    calc
      _ ≤ C*(M+M) := mul_le_mul_of_nonneg_left (add_le_add (hmax hx) (hmax hx')) hC.le
      _ = _ := by ring
  have hg' (x : T) (hx : x ∈ S) : ‖fderiv ℝ U x‖ ≤ 2*C*M*s := by
    have ha := (convex_closedBall (0:T) s).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hg y (hsub hy)) hb' hz hx
    rw [hg0,sub_zero,sub_zero] at ha
    have he : ‖gradient U x‖ = ‖fderiv ℝ U x‖ :=
      (InnerProductSpace.toDual ℝ T).symm.norm_map _
    rw [← he]
    exact ha.trans (mul_le_mul_of_nonneg_left (by simpa [S,mem_closedBall] using hx)
      (by positivity))
  have hu := (convex_closedBall (0:T) s).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hd y (hsub hy)) hg' hz hz'
  rw [h0,sub_zero,sub_zero,Real.norm_eq_abs] at hu
  have hM : M ≤ (2*C*s^2)*M := calc
    _ ≤ 2*C*M*s*‖z‖ := hu
    _ ≤ 2*C*M*s*s := mul_le_mul_of_nonneg_left (by simpa [S,mem_closedBall] using hz') (by positivity)
    _ = _ := by ring
  have hmz : M ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hM) (mul_lt_of_lt_one_left h hsmall)
  refine ⟨s,hs,hR',fun x hx => ?_⟩
  exact abs_nonpos_iff.mp (le_trans (hmax (ball_subset_closedBall hx)) hmz)

end Crossing.Contact
end
