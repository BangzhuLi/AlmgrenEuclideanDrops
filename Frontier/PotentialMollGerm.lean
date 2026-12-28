import Frontier.LocalGradient

/-! A fixed extension supplies the convolution limit at one point.
Only its germ and its global Lipschitz bound are used. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {k ψ φ : Model.X n → ℝ} {x : Model.X n}
  {D : Model.X n →L[ℝ] Model.X n} {L : ℝ≥0}

theorem gradient_germ_eq (h : ψ =ᶠ[𝓝 x] φ) :
    gradient ψ =ᶠ[𝓝 x] gradient φ := by
  have h₀ : ∀ᶠ z in 𝓝 x, ψ z = φ z := h
  filter_upwards [h₀.eventually_nhds] with z hz
  have he : ψ =ᶠ[𝓝 z] φ := hz
  unfold gradient
  rw [he.fderiv_eq]

theorem relative_gradient_germ (h : ψ =ᶠ[𝓝 x] φ)
    (hd : HasFDerivWithinAt (gradient ψ) D {z | DifferentiableAt ℝ ψ z} x) :
    HasFDerivWithinAt (gradient φ) D {z | DifferentiableAt ℝ φ z} x := by
  have h₀ : ∀ᶠ z in 𝓝 x, ψ z = φ z := h
  have hs : {z | DifferentiableAt ℝ ψ z} =ᶠ[𝓝 x] {z | DifferentiableAt ℝ φ z} := by
    filter_upwards [h₀.eventually_nhds] with z hz
    have he : ψ =ᶠ[𝓝 z] φ := hz
    exact propext (he.differentiableAt_iff (𝕜 := ℝ))
  have hg := (gradient_germ_eq h).symm
  exact ((hasFDerivWithinAt_congr_set hs).mp hd).congr_of_eventuallyEq
    (hg.filter_mono nhdsWithin_le_nhds) hg.eq_of_nhds

theorem potentialMoll_germ_limit (he : ψ =ᶠ[𝓝 x] φ)
    (hd : HessianAt ψ D x) (hl : LipschitzWith L φ) (hc : ConvexOn ℝ univ φ)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) :
    Tendsto (fun r => gradient (potentialMoll volume k φ r) x)
        (𝓝[>] 0) (𝓝 (gradient ψ x)) ∧
      Tendsto (fun r => fderiv ℝ (gradient (potentialMoll volume k φ r)) x)
        (𝓝[>] 0) (𝓝 D) := by
  have ha : ∀ᵐ y ∂volume, y ∈ {z | DifferentiableAt ℝ φ z} := hl.ae_differentiableAt
  obtain ⟨h₁,h₂⟩ := moll_tendsto_within (gradient_measurable φ)
    (gradient_norm_le_lip hl) ha (relative_gradient_germ he hd.2.1) hk hs hp hm
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      gradient (potentialMoll volume k φ r) = moll volume k (gradient φ) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (smooth_potential_moll hl hc hk hs hp hm hr).2.2.2
  rw [(gradient_germ_eq he).eq_of_nhds]
  exact ⟨h₁.congr' (hg.mono fun _ h => congrFun h.symm x),
    h₂.congr' (hg.mono fun _ h => congrArg (fun g => fderiv ℝ g x) h.symm)⟩

end Crossing.Contact
end
