module

public import Frontier.LevelApprox
public import Frontier.LevelVolume

@[expose] public section

/-! Compact and interior bounds for sublevels of the true signed support. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {k : Model.X n → ℝ} {h : ℝ}

theorem signed_sublevel_compact (hn : 1 ≤ n) (hk : Model.body K) (a : ℝ) :
    IsCompact {x | signedSupport K x ≤ a} := by
  have hc := hk.1.add (isCompact_closedBall (0 : Model.X n) |a|)
  refine hc.of_isClosed_subset (isClosed_le (continuous_signedSupport hn hk) continuous_const) ?_
  intro x hx
  change signedSupport K x ≤ a at hx
  rcases le_or_gt (signedSupport K x) 0 with hx₀|hx₀
  · exact ⟨x,(signedSupport_nonpos_iff hn hk).mp hx₀,0,
      by rw [mem_closedBall,dist_self]; exact abs_nonneg _,add_zero _⟩
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  refine ⟨_,(signedMax_outer hk hu).1,signedSupport K x • u,?_,sub_add_cancel _ _⟩
  rw [mem_closedBall,dist_zero_right,norm_smul_of_nonneg hx₀.le,hu.1,mul_one]
  exact hx.trans (le_abs_self _)

theorem signed_inner_ball (hn : 1 ≤ n) (hk : Model.body K) :
    ∃ (c : Model.X n) (s : ℝ), 0 < s ∧
      closedBall c s ⊆ {x | signedSupport K x ≤ -s} := by
  obtain ⟨c,hc⟩ := hk.2.2
  have hd : signedSupport K c < 0 := by
    refine lt_of_le_of_ne ((signedSupport_nonpos_iff hn hk).mpr (interior_subset hc)) ?_
    exact fun he => ((signedSupport_zero_iff hn hk).mp he).2 hc
  refine ⟨c,-signedSupport K c / 2,by linarith,?_⟩
  intro x hx
  have h := (signedSupport_lipschitz hn hk).dist_le_mul x c
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
  change signedSupport K x ≤ _
  linarith only [(abs_le.mp h).2,mem_closedBall.mp hx]

theorem tubeLevel_convex (hn : 1 ≤ n) (hk : Model.body K)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h) :
    ConvexOn ℝ univ (tubeLevel K k h) := by
  have hc := (signed_potentialMoll_smooth hn hk hp hs hpos hm hh).2.1
  have hq : ConvexOn ℝ univ (fun x : Model.X n => ‖x‖^2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  exact hc.add (hq.smul (show 0 ≤ h/2 by positivity))

theorem level_frontier_value {f : Model.X n → ℝ} (hf : Continuous f)
    (hx : x ∈ frontier {y | f y ≤ t}) : f x = t := by
  have hl : f x ≤ t := (isClosed_le hf continuous_const).closure_subset hx.1
  exact hl.eq_or_lt.resolve_right fun h =>
    hx.2 (interior_maximal (show {z | f z < t} ⊆ {z | f z ≤ t} from fun z hz =>
      (show f z < t from hz).le) (isOpen_lt hf continuous_const) h)

end Crossing.Contact
end
