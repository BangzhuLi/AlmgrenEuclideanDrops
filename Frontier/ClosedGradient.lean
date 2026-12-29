module

public import Frontier.ChartSlope
public import Frontier.EnvelopeComparison

@[expose] public section

/-! Differentiability relative to the closed convex body, including its boundary. -/
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {p : X → X} {f : X → ℝ} {c B ρ : ℝ}

theorem gradient_within_of_support
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (p x) (y - x) ≤ f y)
    (hp : ContinuousOn p K) {x : X} (hx : x ∈ K) : HasGradientWithinAt f (p x) K x := by
  have ht : Tendsto (fun y => ‖p y - p x‖) (𝓝[K] x) (𝓝 0) := by
    simpa using ((hp x hx).sub (continuousWithinAt_const (b := p x))).norm.tendsto
  rw [hasGradientWithinAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h := hs x hx y hy
  have h' := hs y hy x hx
  rw [← neg_sub y x, inner_neg_right] at h'
  have hb : ‖f y - f x - inner ℝ (p x) (y - x)‖ ≤ ‖p y - p x‖ * ‖y-x‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [h])]
    refine le_trans ?_ ((le_abs_self _).trans (abs_real_inner_le_norm (p y - p x) (y-x)))
    rw [inner_sub_left]
    linarith only [h']
  by_cases he : y = x
  · subst y
    simp
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg _))).trans_eq
    (by rw [mul_comm ‖p y - p x‖, inv_mul_cancel_left₀ hn])

theorem envelope_regular_of_charts [Nontrivial X]
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (hgeo : ChartData K c B ρ) :
    ∃ u : X → X, LipschitzOnWith (2 * chartCost X c B ρ) u K ∧
      Supports (envelope K) u K ∧
      (∀ x ∈ K, HasGradientWithinAt (envelope K) (u x) K x) ∧
      (∀ x ∈ interior K, HasGradientAt (envelope K) (u x) x) := by
  obtain ⟨u,hl,hs⟩ := field_of_slope_bound hk hc hint (slope_of_charts hk hc hgeo)
  exact ⟨u,hl,hs,fun _ hx => gradient_within_of_support hs hl.continuousOn hx,
    fun _ hx => Crossing.Jacobian.gradient_of_support_field hs hl.continuousOn hx⟩

end Crossing.Contact
end
