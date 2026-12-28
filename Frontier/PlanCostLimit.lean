import Frontier.PlanGradTriangle
import Frontier.PlanClipTest
import Frontier.PlanApproxLimit

/-! Passing linear costs to the limit when the potential, source and
coupling all change. The target needs just a first moment. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
    {R L : ℝ} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
    {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}
    {ν : FiniteMeasure (Model.X n × Model.X n)} {l : Filter ℕ}

theorem varying_linear_cost_limit
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : IsCompact K) (hb : K ⊆ closedBall 0 R)
    (hs : ∀ j, IsCompact (S j)) (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (he : MeasurableSet E) (hi : IntegrableOn id E)
    (hg : ConvexOn ℝ univ g) (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hc : ∀ j, ContDiff ℝ 2 (f j))
    (h₀ : ∀ x ∈ closedBall 0 R, ‖gradient g x‖ ≤ L)
    (h₁ : ∀ j, ∀ x ∈ closedBall 0 R, ‖gradient (f j) x‖ ≤ L)
    (hgrad : Tendsto (fun j => ∫ x in closedBall 0 R,
      ‖gradient (f j) x-gradient g x‖) atTop (𝓝 0))
    (hπ : ∀ j, Model.coupling (S j) E (π j))
    (hν : Model.coupling K E ν) (hl : l ≤ atTop) (ht : Tendsto π l (𝓝 ν)) :
    Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure)
      l (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure)) := by
  have hC (m : ℕ) : 0 ≤ L*((m:ℝ)+R) := mul_nonneg hL (add_nonneg (Nat.cast_nonneg _) hR)
  let u := fun m k => planClipTest (hc k) (hC m)
  have hd : Tendsto (fun m : ℕ => 3*L*(∫ y in E, max (‖y‖-(m:ℝ)) 0)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (plan_tail_limit hi).const_mul (3*L)
  apply plan_approx_limit (A := fun m => (m:ℝ)+R) hl hgrad hd
    (fun m k => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht (u m k))
  · intro m k j
    refine (plan_clip_integral hR hL (Nat.cast_nonneg m) (hf j)
      (hs j) (hsub j) he hi (hπ j) (h₁ j) (h₁ k)
      (planClipTest_integrable (hc k) (hC m) (π j))).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (plan_grad_triangle (h₁ j) h₀ (h₁ k))
      (add_nonneg (Nat.cast_nonneg m) hR)) le_rfl
  · intro m k
    have h := plan_clip_integral hR hL (Nat.cast_nonneg m) hg hk hb he hi hν
      h₀ (h₁ k) (planClipTest_integrable (hc k) (hC m) ν)
    simp_rw [norm_sub_rev (gradient g _) (gradient (f k) _)] at h
    exact h

end Crossing.Contact
end
