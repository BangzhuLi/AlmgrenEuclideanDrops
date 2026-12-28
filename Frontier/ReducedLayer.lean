import Frontier.ReducedVariation
import Frontier.OriginalLimitLayer

/-! Keep the same uniform constant, coupling, target and translation.
Move only the boundary integral to the canonical reduced boundary. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ}

namespace OriginalFamily
variable {K : Set (Model.X n)} {v c M r R : ℝ}
  {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {b e : ℕ → ℝ}

theorem aligned_reduced (h : OriginalFamily K v c M r R S f b e)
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
                  (∫ y in reducedBoundary F, (min 1 (infDist y (frontier (S j)))) ^ 2
                    ∂(indicatorGradient F).variation) +
                  (∫ y in symmDiff F (S j), min 1 (infDist y (frontier (S j)))) ≤ C * d := by
  obtain ⟨C,hC,hb⟩ := h.aligned_perimeter hn hv hr hr' hR hc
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
  obtain ⟨h₃,ν,hν,hb'⟩ := h₂.2 t hmin
  have hfin := hvol.trans_ne (h.stationarity j).1.1.measure_ne_top
  refine ⟨h₃,?_⟩
  dsimp only [F]
  rw [centered_reduced_variation hn he hfin t hν]
  exact hb'

end OriginalFamily

open Alignment
def HasReducedLimitLayer (g : Model.X n → ℝ) (K : Set (Model.X n)) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Model.X n), Model.finitePerimeter E →
    volume E = ENNReal.ofReal v → IntegrableOn id E →
    ∃ (π : Measure (Model.X n × Model.X n)) (t : Model.X n),
      Model.coupling K E π ∧ (∀ z, planCost π t ≤ planCost π z) ∧
      let F := (fun y => y-t) '' E
      (∫ z, min 1 (‖z.2-z.1-t‖^2) ∂π) + volume.real (symmDiff F K)^2 +
          (∫ y in reducedBoundary F, (min 1 (infDist y (frontier K)))^2
            ∂(indicatorGradient F).variation) +
          (∫ y in symmDiff F K, min 1 (infDist y (frontier K))) ≤ C * Model.gap g K E

theorem HasLimitLayer.reduced {K : Set (Model.X n)} {v : ℝ} {g : Model.X n → ℝ}
    (h : HasLimitLayer g K v) (hn : 1 ≤ n) : HasReducedLimitLayer g K v := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  intro E he hvol hi
  obtain ⟨π,t,hπ,hmin,ν,hν,hd⟩ := hb E he hvol hi
  refine ⟨π,t,hπ,hmin,?_⟩
  intro F
  dsimp only [F]
  rw [centered_reduced_variation hn he (hvol.trans_ne ENNReal.ofReal_ne_top) t hν]
  exact hd

end Crossing.Contact
end
