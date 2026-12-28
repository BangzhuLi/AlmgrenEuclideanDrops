import Frontier.PotentialMollVarying
import Frontier.PotentialMollBound

/-! Local compact agreement supplies a common germ, pointwise jet
limits and uniform gradient bounds on compact subsets. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {k ψ : Model.X n → ℝ} {x : Model.X n}
  {Ω U K : Set (Model.X n)} {B : ℝ} {D : Model.X n →L[ℝ] Model.X n}
  {Φ : ℕ → Model.X n → ℝ} {L : ℕ → ℝ≥0} {s : ℕ → ℝ}

theorem compact_agreement_germ (ho : IsOpen Ω)
    (he : ∀ K, IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, EqOn ψ (Φ i) K)
    (hx : x ∈ Ω) : ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn ψ (Φ i) W := by
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hh : closedBall x (d/2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hd)).trans hs
  exact ⟨_,closedBall_mem_nhds x (half_pos hd),he _ (isCompact_closedBall _ _) hh⟩

theorem potentialMoll_varying_compact_limit (ho : IsOpen Ω)
    (he : ∀ K, IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, EqOn ψ (Φ i) K)
    (hx : x ∈ Ω)
    (hd : HessianAt ψ D x)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    Tendsto (fun i => gradient (potentialMoll volume k (Φ i) (s i)) x)
        atTop (𝓝 (gradient ψ x)) ∧
      Tendsto (fun i => fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) x)
        atTop (𝓝 D) :=
  potentialMoll_varying_limit (compact_agreement_germ ho he hx) hd hl hc hk hs hp hm hr

theorem potentialMoll_gradient_compact_agreement (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hUΩ : U ⊆ Ω)
    (ho : IsOpen Ω) (hψ : ConvexOn ℝ Ω ψ)
    (he : ∀ K, IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, EqOn ψ (Φ i) K)
    (hH : 0 ≤ B)
    (hB : ∀ x ∈ U, ∀ w, (∀ z ∈ Ω, ψ x + inner ℝ w (z-x) ≤ ψ z) → ‖w‖ ≤ B)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ‖gradient (potentialMoll volume k (Φ i) (s i)) y‖ ≤ B :=
  potentialMoll_gradient_of_subgradient_bound hK hU hKU hUΩ hψ
    (fun _ hx => compact_agreement_germ ho he (hUΩ (hKU hx)))
    hH hB hl hc hk hs hp hm hr

end Crossing.Contact
end
