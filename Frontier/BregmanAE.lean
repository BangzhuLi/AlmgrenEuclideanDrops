module

public import Frontier.StrictSupport

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- Every coupling sees a differentiability point of the finite convex
potential in its first coordinate almost everywhere. -/
theorem coupling_differentiable_ae (hg : ConvexOn ℝ univ g)
    (hπ : Model.coupling K E π) : ∀ᵐ z ∂π, DifferentiableAt ℝ g z.1 := by
  apply ae_of_ae_map (measurable_fst.aemeasurable (μ := π))
  rw [hπ.2.1]
  apply ae_restrict_of_ae
  let B (i : ℕ) := Metric.closedBall (0 : Model.X n) i
  have hd : ∀ᵐ x ∂volume, ∀ i : ℕ, x ∈ B i → DifferentiableWithinAt ℝ g (B i) x := by
    rw [ae_all_iff]
    intro i
    have hl : LocallyLipschitzOn (B i) g :=
      (locallyLipschitzOn_univ.mpr hg.locallyLipschitz).mono (subset_univ _)
    obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    exact (ae_restrict_iff' measurableSet_closedBall).mp
      (hL.ae_differentiableWithinAt (μ := volume) measurableSet_closedBall)
  filter_upwards [hd] with x hx
  obtain ⟨i,hi⟩ := exists_nat_gt (dist x 0)
  exact (hx i (Metric.mem_closedBall.mpr hi.le)).differentiableAt
    (mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))
      Metric.ball_subset_closedBall)

def bregmanCost (g : Model.X n → ℝ) (z : Model.X n × Model.X n) : ℝ :=
  g z.2 - g z.1 - Model.linearCost g z

theorem coupling_bregman_nonneg (hg : ConvexOn ℝ univ g)
    (hπ : Model.coupling K E π) : 0 ≤ᵐ[π] bregmanCost g := by
  filter_upwards [coupling_differentiable_ae hg hπ] with z hz
  have h : g z.1 + inner ℝ (gradient g z.1) (z.2 - z.1) ≤ g z.2 :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hz.hasFDerivAt z.2 (mem_univ _)
  change 0 ≤ g z.2 - g z.1 - inner ℝ (gradient g z.1) (z.2 - z.1)
  linarith only [h]

/-- A zero Bregman integral for an actual plan forces the two sets to agree. -/
theorem sets_ae_eq_of_bregman_zero (hg : StrictConvexOn ℝ univ g)
    (hk : MeasurableSet K) (he : MeasurableSet E) (hπ : Model.coupling K E π)
    (hi : Integrable (bregmanCost g) π) (hz : ∫ z, bregmanCost g z ∂π = 0) :
    E =ᵐ[volume] K := by
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (coupling_bregman_nonneg hg.convexOn hπ) hi).mp hz
  apply sets_ae_eq_of_diagonal hk he hπ
  filter_upwards [coupling_differentiable_ae hg.convexOn hπ,h] with z hd heq
  by_contra hne
  exact (strict_support_remainder hg hd hne).ne' heq

end Crossing.Contact
end
