module

public import Frontier.TubeEuler

@[expose] public section

/-! Uniform spatial bound on the rolling collar. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

/-- A common compact set controls both the position and potential of the potential
throughout the thin layer, before choosing either the kernel or the scale. -/
theorem signed_tube_controls (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hg : LocallyLipschitz g) (a : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |signedSupport K x| < r/4 →
      ‖x‖ ≤ L ∧ |g x - a| ≤ L := by
  let D := K + closedBall (0 : Model.X n) (r/4)
  have hc : IsCompact D := hk.1.add (isCompact_closedBall _ _)
  have hmem (x) (hx : |signedSupport K x| < r/4) : x ∈ D := by
    have h : -(r/2) < signedSupport K x := by linarith [(abs_lt.mp hx).1]
    have hp : normalFoot K x ∈ K := hk.1.isClosed.closure_subset
      (frontier_subset_closure (normalFoot_collar hn hk hr hs h).1)
    refine ⟨_,hp,x - normalFoot K x,?_,by abel_nf⟩
    have hu := ((signed_collar hn hk hr hs).2.1 x h).1
    rw [mem_closedBall,dist_zero_right,normalFoot,sub_sub_cancel,norm_smul,hu,
      mul_one,Real.norm_eq_abs]
    exact hx.le
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (hg.continuous.sub (continuous_const (y := a))).continuousOn
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := Model.X n)).continuousOn
  refine ⟨max 0 (max R M),le_max_left _ _,?_⟩
  intro x hx
  refine ⟨(hR x (hmem x hx)).trans (le_max_of_le_right (le_max_left _ _)),?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hM x (hmem x hx)).trans (le_max_of_le_right (le_max_right _ _))


end Crossing.Contact
end
