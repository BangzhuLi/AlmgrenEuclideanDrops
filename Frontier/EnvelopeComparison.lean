module

public import Frontier.ExtendSupport

@[expose] public section

/-! L07. The same supporting field works for every positive parameter.
The transport data and their full measure set may depend on that parameter. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {f : X → ℝ}

open Crossing.OT Crossing.Alex
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {E : Set X} {a b : X} {R L : ℝ≥0}

/-- Comparison for the actual envelope. The Lipschitz estimate and the
curvature law remain explicit. There is no attainment or field input. -/
theorem comparison_of_envelope
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hL : SlopeBound K L)
    (hn : 1 ≤ Module.finrank ℝ X) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hf : ConcaveOn ℝ K f)
    (hlaw : BoundaryLaw K f) :
    ∃ u : X → X, LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (C : ℝ≥0) (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X),
      let F := envelope K
      let p := slope F u δ
      let ν := (μ.restrict K).map p
      let σ := μ.restrict E
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      ∀ᵐ x ∂μ.restrict K,
        let G := (fderiv ℝ p x).toLinearMap
        let Hx := (H (p x)).toLinearMap
        let Ux := (U (gradient Φ (p x))).toLinearMap
        let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
        let D := (fderiv ℝ normal (p x)).toLinearMap
        let β := (height F δ x * W (p x))⁻¹
        SpectralPair G Hx Ux ∧ Pointwise G Hx Ux Lx D β ∧
        Applied G Hx Ux Lx D β (f x) (((L : ℝ)/(dist a b/2)^3)*δ^2) := by
  obtain ⟨u,hu,hs⟩ := field_of_slope_bound hk hc hint hL
  refine ⟨u,hu,hs,fun δ hδ => ?_⟩
  exact comparison_of_boundary hk hc hint he hR hmass hδ (envelope_le hk) hs hu
    hn ha hb hab hf (fun _ hx => envelope_attained hk (interior_subset hx)) hlaw

end Crossing.Contact
end
