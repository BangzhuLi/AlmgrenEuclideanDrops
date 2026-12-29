module

public import Frontier.OuterPoint
public import Frontier.LevelApprox
public import Frontier.PotLocal

@[expose] public section

open Set MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p : Model.X n} {r R a : ℝ}

theorem exists_outer_flux (hn : 1 ≤ n) (hk : Model.body K)
    (hp : signedSupport K p ≤ -r) (hr : 0 < r)
    (hR : 0 < R) (hsub : ∀ x, signedSupport K x ≤ 1 → ‖x-p‖ ≤ R)
    (ha : 0 < a) :
    ∃ V : Model.X n → Model.X n, ContDiff ℝ 1 V ∧
      (∀ x, ‖V x‖ ≤ (outerHeight K 0 x)^2) ∧
      ∀ x, outerHeight K 0 x ≤ (2 / (r/R)^2) * traceDiv V x +
        (outerHeight K 0 x)^2 + 3*a := by
  obtain ⟨k,hk',hs,hpos,hi,he⟩ := exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  have hcomp : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  let G := potentialMoll volume k (signedSupport K) a
  obtain ⟨hg,hcv,hl,_⟩ := signed_potentialMoll_smooth hn hk hk' hs hpos hi ha
  let F := fun x => G x - a
  have hf : ContDiff ℝ 2 F := (hg.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).sub contDiff_const
  have hc : ConvexOn ℝ univ F := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy u v hu hv heq
    have h := hcv.2 hx hy hu hv heq
    unfold F G
    simp only [smul_eq_mul] at h ⊢
    linarith only [h,congrArg (· * a) heq]
  have hl' : LipschitzWith 1 F := by
    intro x y
    unfold F
    rw [edist_sub_right]
    exact hl x y
  have hub (x) : F x ≤ signedSupport K x := by
    have h := (tubeLevel_value hn hk hk'.continuous hs hpos hi ha x).2
    unfold tubeLevel levelTilt at h
    unfold F G
    linarith only [h]
  refine outer_flux_of_minorant hf hc hl' ((hub _).trans hp) hr hR hsub ha hub ?_
  intro x
  have h := le_potentialMoll_even (signedSupport_convex hn hk) hk'.continuous hcomp hpos hi he a x
  unfold F G
  linarith only [ha,h]

end Crossing.Contact
end
