module

public import Frontier.ApproxCoupling
public import Frontier.SmoothSequence
public import Frontier.MovingLimit

@[expose] public section

/-! Uniform error at equal volume for mollified data. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E : Set (Model.X n)} {G H : Model.X n → ℝ} {R : ℝ≥0} {P ε : ℝ}

/-- Uniform error for one smooth body. The scalar curvature is extended
smoothly by H. Neither convexity of a - H nor regularity of g is used. -/
theorem bounded_approx_plan (hn : 1 ≤ n) (he : Bornology.IsBounded E)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K)
    (hs : Model.stationary (fun x => a - H x) K a) (hh : ContDiff ℝ 2 H)
    (hK : K ⊆ closedBall 0 R) (hE : E ⊆ closedBall 0 R)
    (hp : (Model.perimeter K).toReal ≤ P)
    (hε : 0 < ε) (hH : ∀ x ∈ frontier K, |H x + g x - a| ≤ ε)
    (hG : ContDiff ℝ 2 G) (hc : ConvexOn ℝ univ G)
    (hg : ∀ x ∈ closedBall (0 : Model.X n) R, |G x - g x| ≤ ε) :
    ∃ π : FiniteMeasure (Model.X n × Model.X n), Model.coupling K E π ∧
      Integrable (Model.linearCost G) π.toMeasure ∧
      (Model.perimeter K).toReal ≤ (Model.perimeter E).toReal +
        (∫ z, Model.linearCost G z ∂π.toMeasure) + 8*P*(R:ℝ)*ε := by
  have hη : ∀ x ∈ frontier K, |H x + G x - a| ≤ 2*ε := by
    intro x hx
    have hx' := hs.1.1.isClosed.frontier_subset hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hH x hx)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hg x (hK hx'))
    exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
  have hT : ∀ x ∈ K, ‖x‖ ≤ R := fun _ hx => mem_closedBall_zero_iff.mp (hK hx)
  have hR : ∀ x ∈ E, ‖x‖ ≤ R := fun _ hx => mem_closedBall_zero_iff.mp (hE hx)
  obtain ⟨π,hπ,hi,hle⟩ := approx_stationary_coupling hn hs hh hG
    (hc.subset (subset_univ _) hs.1.2.1) (by positivity) hη hT hR he hf hm
  refine ⟨⟨π,hπ.1⟩,hπ,hi,?_⟩
  change (Model.perimeter K).toReal ≤ (Model.perimeter E).toReal +
    (∫ z, Model.linearCost G z ∂π) + _
  linarith only [hle,mul_le_mul_of_nonneg_right hp (show 0 ≤ (R : ℝ)*ε by positivity)]

end Crossing.Contact
end
