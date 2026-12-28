import Frontier.ReducedExact
import Frontier.ReducedPassage
import Frontier.ReducedLayer

/-! Paper I §9.1 and Theorem 11.1. Transfer the weighted estimates to
Euclidean surface measure. The exact surface representation is applied to
each translated target without changing the flux constant. -/
open Set Metric MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n}
  {T : ℕ → Model.X n × Model.X n → Model.X n}
  {ψ φ : Model.X n → ℝ}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ} {f : Model.X n → ℝ}

theorem restricted_variation_surface (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    (indicatorGradient E).variation.restrict (reducedBoundary E) = reducedSurface E := by
  rw [← reduced_exact hn he hv,indicatorGradient_variation hn he hv,
    (isPerimeterNormal_outerNormal hn he hv).concentrated he]

theorem surface_flux_passage (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hk : Measurable k)
    (ha : ∀ y, |k y| ≤ R) (hT : ∀ j, FluxTest (T j) C A B)
    (hd : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧
      (∫ y, k y ∂reducedSurface E) ≤
        C * inverseLoss E ψ U + ∫ y in E, f y := by
  have bound := reduced_flux_passage hn he hv hk ha hT hd hφ hpair hU hl
  rw [restricted_variation_surface hn he hv] at bound
  exact bound

theorem FluxTest.surface_passage (h : FluxTest F C A B) (hn : 1 ≤ n)
    (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    (∫ y, k y ∂reducedSurface E) ≤
      C * inverseLoss E ψ U + ∫ y in E, fluxTrace F (gradient ψ y) y (U y) := by
  have bound := h.reduced_passage hn he hv hk ha hd hφ hpair hU
  rw [restricted_variation_surface hn he hv] at bound
  exact bound

namespace OriginalFamily
variable {K : Set (Model.X n)} {v c M r R : ℝ}
  {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {b e : ℕ → ℝ}

theorem aligned_surface (h : OriginalFamily K v c M r R S f b e)
    (hn : 1 ≤ n) (hv : 0 < v)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 < R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ E : Set (Model.X n), Model.finitePerimeter E →
      volume E = volume (S j) → IntegrableOn id E →
      (∃! μ, IsPerimeterMeasure E μ) ∧
      ∀ (u : Model.X n → Model.X n) (L : ℝ≥0),
        Supports (envelope (S j)) u (S j) → LipschitzOnWith L u (S j) →
        let p := slope (envelope (S j)) u 0
        (∃ φ H U, ZeroScalePair (S j) E p φ H U) ∧
          ∀ φ H U, ZeroScalePair (S j) E p φ H U →
            let Y := gradient φ ∘ p
            let d := reducedInverseDeficit (S j) E p (dualValue φ) H U
              (fun z => (radius (envelope (S j)) u z)⁻¹)
            (∃ t, ∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) ∧
            ∀ t, (∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) →
              let F := (fun y => y-t) '' E
              (∀ μ, IsPerimeterMeasure E μ → Alignment.total (S j) E Y μ t ≤ C * d) ∧
                Alignment.cost (S j) Y t + volume.real (symmDiff F (S j)) ^ 2 +
                  (∫ y, (min 1 (infDist y (frontier (S j)))) ^ 2
                    ∂reducedSurface F) +
                  (∫ y in symmDiff F (S j), min 1 (infDist y (frontier (S j)))) ≤ C * d := by
  obtain ⟨C,hC,hb⟩ := h.aligned_reduced hn hv hr hr' hR hc
  refine ⟨C,hC,?_⟩
  intro j E he hvol hi
  have hd := hb j E he hvol hi
  refine ⟨hd.1,?_⟩
  intro u L hu hl p
  have h₁ := hd.2 u L hu hl
  refine ⟨h₁.1,?_⟩
  intro φ H U hjet Y d
  have h₂ := h₁.2 φ H U hjet
  refine ⟨h₂.1,?_⟩
  intro t hmin F
  obtain ⟨h₃,hb'⟩ := h₂.2 t hmin
  have hfin := hvol.trans_ne (h.stationarity j).1.1.measure_ne_top
  obtain ⟨hf,hV⟩ := recenter_finite_for_layer hn he hfin t
  refine ⟨h₃,?_⟩
  rw [restricted_variation_surface hn hf hV] at hb'
  exact hb'

end OriginalFamily
end Crossing.Contact
end
