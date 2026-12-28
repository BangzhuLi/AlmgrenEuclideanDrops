import Frontier.ConvexFamily
import Frontier.SmoothGradient

/-! Locally uniform convergence of convex functions controls the
gradients on each compact set and identifies their pointwise limit
where the limiting potential has a gradient. -/
open Set Filter MeasureTheory Metric Crossing.Alex
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}

theorem convex_family_gradient_bound (hg : ConvexOn ℝ univ g)
    (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ closedBall 0 R, ‖gradient g x‖ ≤ L) ∧
      ∀ j, ∀ x ∈ closedBall 0 R, ‖gradient (f j) x‖ ≤ L := by
  let r := |R|+1
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : R < r := (le_abs_self R).trans_lt (lt_add_one _)
  obtain ⟨B,_,hb,hb'⟩ := convex_family_bound hf hg (hu (3*r+1))
  let C := (2*B/(1/2)).toNNReal
  have h (a : Model.X n → ℝ) (hc : ConvexOn ℝ univ a)
      (ha : ∀ x ∈ closedBall 0 (3*r+1), |a x| ≤ B) :
      ∀ x ∈ closedBall 0 R, ‖gradient a x‖ ≤ (C : ℝ) := by
    intro x hx
    change ‖(InnerProductSpace.toDual ℝ (Model.X n)).symm (fderiv ℝ a x)‖ ≤ (C : ℝ)
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball ht hx)) ball_subset_closedBall)
      (convex_family_lipschitz hr hc ha)
  exact ⟨C,C.coe_nonneg,h g hg hb,fun j => h (f j) (hf j) (hb' j)⟩

theorem convex_family_gradient_tendsto (hg : ConvexOn ℝ univ g)
    (hf : ∀ j, ConvexOn ℝ univ (f j)) (hs : ∀ j, ContDiff ℝ 2 (f j))
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    {x : Model.X n} (hx : DifferentiableAt ℝ g x) :
    Tendsto (fun j => gradient (f j) x) atTop (𝓝 (gradient g x)) := by
  have h (y : Model.X n) := (hu ‖y‖).tendsto_at (x := y) (by simp)
  obtain ⟨L,_,_,hb⟩ := convex_family_gradient_bound hg hf hu ‖x‖
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hh
  obtain ⟨w,hw,φ,hφ,hlim⟩ := ((isCompact_closedBall (0 : Model.X n) L).inter_right
    (isClosed_le (continuous_const (y := ε))
      (continuous_id.dist (continuous_const (y := gradient g x))))).tendsto_subseq'
    (x := fun j => gradient (f j) x)
    ((not_eventually.mp hh).mono (fun j hj => ⟨mem_closedBall_zero_iff.mpr
      (hb j x (by simp)),not_lt.mp hj⟩))
  have hw' : gradient g x = w := by
    apply gradient_eq_of_support hx
    intro y _
    have h₁ := (h x).comp hφ.tendsto_atTop
    have h₂ := (h y).comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto (h₁.add (hlim.inner tendsto_const_nhds)) h₂
      (Eventually.of_forall fun j => smooth_gradient_support (hs (φ j)) (hf (φ j)) x y)
  have he : ε ≤ dist w (gradient g x) := hw.2
  rw [hw',dist_self] at he
  exact hε.not_ge he

end Crossing.Contact
end
