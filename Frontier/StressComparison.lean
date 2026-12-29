module

public import Frontier.StressIdentity

@[expose] public section

/-! One and the same field, shift and regularization in the integrated
stress estimates and the pointwise transport comparison. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.MetricOT LiMath.Analysis Crossing.OT Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ τ : Measure X} [μ.IsAddHaarMeasure]
  {K E : Set X} {a b : X} {R : ℝ≥0} {l c B ρ : ℝ} {N : X → X} {g : X → ℝ}

theorem comparison_with_stress
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hn : 1 ≤ Module.finrank ℝ X) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hatlas : BoundaryAtlas K (fun x => l - g x) c B ρ)
    (hN : ContDiff ℝ 2 N) (houter : ∀ y n, Outer K y n → N y = n)
    (hτ : τ (skin K) < ∞) (hgauss : GaussLaw K N μ τ) :
    let L := 2 * chartCost X c B ρ
    let m := dist a b / 2
    let C₀ := 1 / m^2
    let D₀ := (1 + (L:ℝ)) / m^3
    let A := (L:ℝ) / m^3
    let f := fun x => l - g x
    ∃ (M : ℝ) (u : X → X), 0 ≤ M ∧ (∀ x ∈ K, |f x| ≤ M) ∧
    LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
    (∀ x ∈ K, HasGradientWithinAt (envelope K) (u x) K x) ∧
    (∀ x ∈ interior K, HasGradientAt (envelope K) (u x) x) ∧
    ∀ δ : ℝ, 0 < δ →
    let Z := normal ∘ slope (envelope K) u δ
    let s := A * δ^2
    TraceControl K N Z (boundaryFactor (envelope K) u δ) δ C₀ D₀ ∧
    |(∫ x in K, traceDiv Z x ∂μ) - (τ (skin K)).toReal| ≤
      (τ (skin K)).toReal * (C₀ * δ^2) ∧
    (∀ (ξ : X → X) (Q : ℝ), ContDiff ℝ 2 ξ → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
      IntegrableOn (pairing Z ξ f s) K μ ∧
      |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
        (τ (skin K)).toReal * ((D₀+C₀*M+A) * δ^2 * Q)) ∧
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
        Applied G Hx Ux Lx D β (f x) s := by
  intro L m C₀ D₀ A f
  obtain ⟨M,u,hM,hf,hl,hs,hst⟩ := stress_of_atlas hk hc hint ha hb hab hatlas hg hN houter hτ hgauss
  obtain ⟨_,hlaw⟩ := atlas_to_charts hatlas
  have hconc : ConcaveOn ℝ K f := (concaveOn_const l hc).sub hconv
  refine ⟨M,u,hM,hf,hl,hs,fun _ hx => gradient_within_of_support hs hl.continuousOn hx,
    fun _ hx => gradient_of_support_field hs hl.continuousOn hx,?_⟩
  intro δ hδ Z s
  obtain ⟨ht,hm,hid⟩ := hst δ hδ
  refine ⟨ht,hm,hid,?_⟩
  exact comparison_of_boundary hk hc hint he hR hmass hδ (envelope_le hk) hs hl
    hn ha hb hab hconc (fun _ hx => envelope_attained hk (interior_subset hx)) hlaw

end Crossing.Contact
end
