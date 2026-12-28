import Frontier.PlanClipIntegral

open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {R L : ℝ} {f g b : Model.X n → ℝ}

theorem plan_grad_triangle
    (hf : ∀ x ∈ closedBall 0 R, ‖gradient f x‖ ≤ L)
    (hg : ∀ x ∈ closedBall 0 R, ‖gradient g x‖ ≤ L)
    (hb : ∀ x ∈ closedBall 0 R, ‖gradient b x‖ ≤ L) :
    (∫ x in closedBall 0 R, ‖gradient f x-gradient b x‖) ≤
      (∫ x in closedBall 0 R, ‖gradient f x-gradient g x‖) +
      (∫ x in closedBall 0 R, ‖gradient b x-gradient g x‖) := by
  have hu := plan_grad_integrable hf hg
  have hv := plan_grad_integrable hb hg
  rw [← integral_add hu hv]
  apply integral_mono (plan_grad_integrable hf hb) (hu.add hv)
  intro x
  simp only [Pi.add_apply]
  simpa only [dist_eq_norm] using
    (dist_triangle_right (gradient f x) (gradient b x) (gradient g x))

end Crossing.Contact
end
