import Frontier.VaryingGradient
import Frontier.BregmanAE
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Gradient convergence on the whole ball, before the source sets or
the transport plans are chosen. No integrability at infinity is imposed. -/
open Set Filter MeasureTheory Metric Crossing.Alex
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}

theorem convex_ae_differentiable_on_ball (hg : ConvexOn ℝ univ g) (R : ℝ) :
    ∀ᵐ x ∂volume.restrict (closedBall (0 : Model.X n) R), DifferentiableAt ℝ g x := by
  let D := closedBall (0 : Model.X n) (R+1)
  obtain ⟨L,hL⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Model.X n) (R+1))
  have h : ∀ᵐ x ∂volume, x ∈ D → DifferentiableWithinAt ℝ g D x :=
    (ae_restrict_iff' measurableSet_closedBall).mp
      (hL.ae_differentiableWithinAt (μ := volume) measurableSet_closedBall)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_closedBall] with x hx hb
  have hu : x ∈ ball (0 : Model.X n) (R+1) := closedBall_subset_ball (lt_add_one R) hb
  exact (hx (ball_subset_closedBall hu)).differentiableAt
    (mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall)

theorem convex_family_gradient_L1 (hg : ConvexOn ℝ univ g)
    (hf : ∀ j, ConvexOn ℝ univ (f j)) (hs : ∀ j, ContDiff ℝ 2 (f j))
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) (R : ℝ) :
    Tendsto (fun j => ∫ x in closedBall (0 : Model.X n) R,
      ‖gradient (f j) x - gradient g x‖) atTop (𝓝 0) := by
  obtain ⟨L,_,hb,hb'⟩ := convex_family_gradient_bound hg hf hu R
  let D := closedBall (0 : Model.X n) R
  let F := fun j x => ‖gradient (f j) x - gradient g x‖
  have hm (j) : AEStronglyMeasurable (F j) (volume.restrict D) :=
    ((gradient_measurable _).sub (gradient_measurable _)).norm.aestronglyMeasurable
  have hi : Integrable (fun _ => L+L) (volume.restrict D) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have hd (j) : ∀ᵐ x ∂volume.restrict D, ‖F j x‖ ≤ L+L := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    dsimp only [F]
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb' j x hx) (hb x hx))
  have ht : ∀ᵐ x ∂volume.restrict D, Tendsto (fun j => F j x) atTop (𝓝 0) := by
    filter_upwards [convex_ae_differentiable_on_ball hg R] with x hx
    simpa only [F,sub_self,norm_zero] using
      ((convex_family_gradient_tendsto hg hf hs hu hx).sub
        (tendsto_const_nhds (x := gradient g x))).norm
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (fun _ => L+L) hm hi hd ht)

end Crossing.Contact
end
