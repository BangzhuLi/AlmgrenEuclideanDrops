module

public import Frontier.RankSlope

@[expose] public section

/-! The flux of the centered second difference has a bounded divergence-form
drift, uniformly in the direction and the length of the translation. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}


def rankDiff {E : Type*} [AddCommGroup E] (f : T → E) (z x : T) : E :=
  f (x+z) + f (x-z) - (f x + f x)

omit [FiniteDimensional ℝ T] in
theorem rankDiff_nonneg (hc : ConvexOn ℝ (ball 0 R) U)
    (hp : x+z ∈ ball (0:T) R) (hm : x-z ∈ ball (0:T) R) :
    0 ≤ rankDiff U z x := by
  have h := hc.2 hp hm (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [show (1/2:ℝ) • (x+z) + (1/2:ℝ) • (x-z) = x by module,smul_eq_mul,smul_eq_mul] at h
  unfold rankDiff
  linarith only [h]

theorem rankDiff_slope (hc : ConvexOn ℝ (ball 0 R) U)
    (hd : ContDiffOn ℝ 1 U (ball 0 R))
    (hL : LipschitzOnWith L (gradient U) (ball 0 R)) (hl : 0 < (L:ℝ))
    (hx : x ∈ ball (0:T) (R/2)) (hp : x+z ∈ ball (0:T) (R/2))
    (hm : x-z ∈ ball (0:T) (R/2)) :
    ‖gradient U (x+z) - gradient U x‖^2 + ‖gradient U (x-z) - gradient U x‖^2 ≤
      4*(L:ℝ)*rankDiff U z x := by
  have ha := rank_slope_square hc hd hL hl hx hp
  have hb := rank_slope_square hc hd hL hl hx hm
  rw [add_sub_cancel_left] at ha
  rw [show x-z-x = -z by abel,inner_neg_right] at hb
  unfold rankDiff
  linarith only [ha,hb]

theorem graphSlopeFlux_diff_lip (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] :
    ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0:T) 2) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (graphSlopeFlux (T := T))) :=
    graphSlopeFlux_contDiff.fderiv_right (by simp)
  exact h.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)

omit [FiniteDimensional ℝ T] in
theorem graphSlopeFlux_remainder
    (hC : LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0:T) 2))
    (hx : x ∈ closedBall (0:T) 2) (hy : y ∈ closedBall (0:T) 2) :
    ‖graphSlopeFlux y - graphSlopeFlux x - fderiv ℝ graphSlopeFlux x (y-x)‖ ≤
      (C:ℝ)*‖y-x‖^2 := by
  rw [sq,← mul_assoc]
  refine ((convex_closedBall (0:T) 2).inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun q _ => graphSlopeFlux_contDiff.differentiable (by simp) q) ?_
    ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩
  intro q hq
  exact (lipschitzOnWith_iff_norm_sub_le.mp hC hq.1 hx).trans
    (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hq.2) C.coe_nonneg)

theorem rankDiff_drift
    (hc : ConvexOn ℝ (ball 0 R) U) (hd : ContDiffOn ℝ 1 U (ball 0 R))
    (hL : LipschitzOnWith L (gradient U) (ball 0 R)) (hl : 0 < (L:ℝ))
    (hC : LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0:T) 2))
    (hU : ∀ w ∈ ball (0:T) R, 1 + ‖gradient U w‖^2 ≤ 4)
    (hx : x ∈ ball (0:T) (R/2)) (hp : x+z ∈ ball (0:T) (R/2))
    (hm : x-z ∈ ball (0:T) (R/2)) :
    ‖rankDiff (graphSlopeFlux ∘ gradient U) z x -
      fderiv ℝ graphSlopeFlux (gradient U x) (rankDiff (gradient U) z x)‖ ≤
      (C:ℝ) * (4*(L:ℝ)*rankDiff U z x) := by
  have hr : 0 < R/2 := dist_nonneg.trans_lt (mem_ball.mp hx)
  have hb : ∀ w ∈ ball (0:T) (R/2), gradient U w ∈ closedBall 0 2 := by
    intro w hw
    rw [mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq (by linarith only [hU w (ball_subset_ball (by linarith : R/2 ≤ R) hw)])
      (by norm_num)
  let F := graphSlopeFlux (T := T)
  let H := fderiv ℝ F (gradient U x)
  let B := fun w => F (gradient U w) - F (gradient U x) - H (gradient U w - gradient U x)
  have he : rankDiff (graphSlopeFlux ∘ gradient U) z x - H (rankDiff (gradient U) z x) =
      B (x+z) + B (x-z) := by
    simp only [B,rankDiff,F,Function.comp_apply,map_sub,map_add]
    abel
  rw [show fderiv ℝ graphSlopeFlux (gradient U x) = H from rfl,he]
  refine (norm_add_le _ _).trans ((add_le_add (graphSlopeFlux_remainder hC (hb x hx) (hb _ hp))
    (graphSlopeFlux_remainder hC (hb x hx) (hb _ hm))).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (rankDiff_slope hc hd hL hl hx hp hm) C.coe_nonneg

end Crossing.Contact
end
