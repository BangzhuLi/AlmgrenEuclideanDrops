import Frontier.TraceMollScaled

/-! One radius works throughout each compact set. The approximating
potential may vary with the index, as in the bounded-slope conjugates. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k ψ : Model.X n → ℝ} {V U S : Set (Model.X n)}
    {m : Measure (Model.X n)}

theorem TraceMeasureOn.potentialMoll_eventually (h : TraceMeasureOn V ψ m)
    (ho : IsOpen U) (hu : U ⊆ V) (hc : IsCompact S) (hS : S ⊆ U)
    {φ : ℕ → Model.X n → ℝ} {L : ℕ → ℝ≥0} {r : ℕ → ℝ}
    (he : ∀ᶠ i in atTop, EqOn ψ (φ i) U)
    (hl : ∀ i, LipschitzWith (L i) (φ i)) (hv : ∀ i, ConvexOn ℝ univ (φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ y ∈ S,
      (∫ x, k ((r i)⁻¹ • (y-x)) / (r i)^n ∂m) = LinearMap.trace ℝ (Model.X n)
        (fderiv ℝ (gradient (potentialMoll volume k (φ i) (r i))) y).toLinearMap := by
  obtain ⟨d,hd,hdU⟩ := hc.exists_cthickening_subset_open ho hS
  have hr₀ : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  filter_upwards [he,hr.eventually self_mem_nhdsWithin,hr₀.eventually (gt_mem_nhds hd)]
    with i hi hi₀ hir
  intro y hy
  refine (h.mono hu).potentialMoll_trace ho hi (hl i) (hv i) hk hs hp hm hi₀ ?_
  intro x hx
  exact hdU (mem_cthickening_of_dist_le _ _ _ _ hy ((mem_closedBall.mp hx).trans
    (le_of_lt (show r i < d from hir))))

end Crossing.Contact
end
