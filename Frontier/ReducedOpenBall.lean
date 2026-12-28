import Frontier.ReducedBorel
import LiMath.Measure.BallAverages

/-! Open and closed balls define the same limiting polar. The comparison is
pointwise on the support, including when arbitrarily small spheres have mass. -/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal MeasureTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    {N : Model.X n → Model.X n} {x : Model.X n}

/-- Use closed balls approaching an open ball from below, and open balls
approaching a closed ball from above. No sphere-null hypothesis is needed. -/
theorem reduced_average_closed_iff_open (hi : Integrable N μ) (hx : x ∈ μ.support)
    (v : Model.X n) :
    Tendsto (fun r => ⨍ y in closedBall x r, N y ∂μ) (𝓝[>] 0) (𝓝 v) ↔
      Tendsto (fun r => ⨍ y in ball x r, N y ∂μ) (𝓝[>] 0) (𝓝 v) :=
  LiMath.Measure.BallAverages.closed_iff_open hi hx v

theorem mem_reducedBoundaryOf_iff_open (hi : Integrable N μ) :
    x ∈ reducedBoundaryOf μ N ↔ (∀ r : ℝ, 0 < r → 0 < μ (ball x r)) ∧
      ∃ v : Model.X n, ‖v‖ = 1 ∧
        Tendsto (fun r => ⨍ y in ball x r, N y ∂μ) (𝓝[>] 0) (𝓝 v) := by
  constructor
  · rintro ⟨h, v, hv, ht⟩
    exact ⟨h, v, hv, (reduced_average_closed_iff_open hi (reduced_ball_support_iff.mp h) v).mp ht⟩
  · rintro ⟨h, v, hv, ht⟩
    exact ⟨h, v, hv, (reduced_average_closed_iff_open hi (reduced_ball_support_iff.mp h) v).mpr ht⟩

end Crossing.Contact
end
