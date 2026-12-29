module

public import Frontier.StressLipschitz
public import Frontier.SurfaceFinite
public import Frontier.PerimeterSurface

@[expose] public section

/-! Comparison data and stress estimates for the model perimeter. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.MetricOT LiMath.Analysis Crossing.OT Crossing.Alex
variable {n : ℕ} {τ : Measure (Model.X n)}
  {K E : Set (Model.X n)} {a b : (Model.X n)} {R : ℝ≥0} {l c B ρ : ℝ} {N : (Model.X n) → (Model.X n)} {g : (Model.X n) → ℝ}

/-- The tests are Lipschitz on K with no global regularity requirement. -/
theorem comparison_with_perimeter
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : volume K = volume E)
    (hn : 1 ≤ Module.finrank ℝ (Model.X n)) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hatlas : BoundaryAtlas K (fun x => l - g x) c B ρ)
    (hN : ContDiff ℝ 2 N) (houter : ∀ y n, Outer K y n → N y = n)
    (hgauss : SmoothGaussLaw K N volume τ) :
    let L := 2 * chartCost (Model.X n) c B ρ
    let m := dist a b / 2
    let C₀ := 1 / m^2
    let D₀ := (1 + (L:ℝ)) / m^3
    let A := (L:ℝ) / m^3
    let f := fun x => l - g x
    Model.finitePerimeter K ∧
    ∃ (M : ℝ) (u : (Model.X n) → (Model.X n)), 0 ≤ M ∧ (∀ x ∈ K, |f x| ≤ M) ∧
    LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
    (∀ x ∈ K, HasGradientWithinAt (envelope K) (u x) K x) ∧
    (∀ x ∈ interior K, HasGradientAt (envelope K) (u x) x) ∧
    ∀ δ : ℝ, 0 < δ →
    let Z := normal ∘ slope (envelope K) u δ
    let s := A * δ^2
    TraceControl K N Z (boundaryFactor (envelope K) u δ) δ C₀ D₀ ∧
    |(∫ x in K, traceDiv Z x ∂volume) - (Model.perimeter K).toReal| ≤
      (Model.perimeter K).toReal * (C₀ * δ^2) ∧
    (∀ (ξ : (Model.X n) → (Model.X n)) (Q : ℝ) (J : ℝ≥0), LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
      IntegrableOn (pairing Z ξ f s) K volume ∧
      |(∫ x in K, pairing Z ξ f s x ∂volume) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂volume| ≤
        (Model.perimeter K).toReal * ((D₀+C₀*M+A) * δ^2 * Q)) ∧
    ∃ (C : ℝ≥0) (φ Φ ψ : (Model.X n) → ℝ) (H U : (Model.X n) → (Model.X n) →L[ℝ] (Model.X n)),
      let F := envelope K
      let p := slope F u δ
      let ν := (volume.restrict K).map p
      let σ := volume.restrict E
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion volume K E p φ Φ ψ H U C R ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      ∀ᵐ x ∂volume.restrict K,
        let G := (fderiv ℝ p x).toLinearMap
        let Hx := (H (p x)).toLinearMap
        let Ux := (U (gradient Φ (p x))).toLinearMap
        let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
        let D := (fderiv ℝ normal (p x)).toLinearMap
        let β := (height F δ x * W (p x))⁻¹
        SpectralPair G Hx Ux ∧ Pointwise G Hx Ux Lx D β ∧
        Applied G Hx Ux Lx D β (f x) s := by
  intro L m C₀ D₀ A f
  have ht := surface_finite_of_smooth hk hc hint hn houter hgauss
  have hG := gauss_of_smooth hk hc hint hN.continuous ht hgauss
  have hp := perimeter_eq_surface_of_gauss hk hc hint
    (hN.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) houter ht hG
  refine ⟨⟨hk.measurableSet,hp.symm ▸ ht⟩,?_⟩
  rw [hp]
  exact comparison_with_stress_lipschitz hk hc hint he hR hmass hn ha hb hab hg hconv
    hatlas hN houter ht hG

end Crossing.Contact
end
