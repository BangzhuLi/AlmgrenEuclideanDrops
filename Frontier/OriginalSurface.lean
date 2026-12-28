import Frontier.SurfacePassage
import Frontier.StationaryPair

/-! Passage for the actual inverse jet, followed by the same map and
the same minimizing translation for all four layer quantities. -/
open Set Metric MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p u : Model.X n → Model.X n}
  {φ g : Model.X n → ℝ} {a : ℝ} {L : ℝ≥0}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

def SurfaceInversePassage (E : Set (Model.X n)) (ψ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop :=
  ∀ (T : ℕ → Model.X n × Model.X n → Model.X n) (f : Model.X n → ℝ) (A B C : ℝ),
    (∀ j, ContDiff ℝ 1 (T j)) →
    (∀ j t, ‖T j t‖ ≤ B) → (∀ j t, ‖fderiv ℝ (T j) t‖ ≤ A) →
    (∀ j z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace (T j) z y Q| ≤ C * inverseCost z Q) →
    (∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) →
    (∀ (k : Model.X n → ℝ), Measurable k → (∃ R, ∀ y, |k y| ≤ R) →
      (∀ j z y ν, ‖ν‖ = 1 →
        k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z))) →
      IntegrableOn f E ∧ (∫ y, k y ∂reducedSurface E) ≤ C * inverseLoss E ψ U + ∫ y in E, f y) ∧
    ((∀ j z y, ‖T j (z,y)‖ ≤ C * (1-‖normal z‖)) →
      IntegrableOn f E ∧ |∫ y in E, f y| ≤ C * inverseLoss E ψ U)

theorem isPerimeterMeasure_reducedSurface (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    IsPerimeterMeasure E (reducedSurface E) := by
  rw [← reduced_exact hn he hv,indicatorGradient_variation hn he hv]
  exact (perimeterMeasure_normal hn he hv).localMass

theorem InversePassage.surface {ψ : Model.X n → ℝ} (h : InversePassage E ψ U)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    SurfaceInversePassage E ψ U := by
  intro T f A B C hs hb hA hD hl
  obtain ⟨h₁,h₂⟩ := h T f A B C hs hb hA hD hl
  exact ⟨h₁ _ (isPerimeterMeasure_reducedSurface hn he hv),h₂⟩

theorem ZeroScalePair.surface_passage
    (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U) (hn : 1 ≤ n)
    (hk : Model.body K) (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    SurfaceInversePassage E (dualValue φ) U := by
  obtain ⟨_,_,ha,_⟩ := interior_slope_geometry hn hk hu hl
  exact (h.passage hn he hv ha).surface hn he hv

namespace OriginalFamily
variable {v c M r R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {b e : ℕ → ℝ}

/-- A simultaneous statement for §§9 and 11.1. Existence of the support
field precedes the target. Only the second clause requires a first moment. -/
theorem surface_tests_layers (h : OriginalFamily K v c M r R S f b e)
    (hn : 1 ≤ n) (hv : 0 < v)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 < R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∃ (L : ℝ≥0) (u : Model.X n → Model.X n),
      LipschitzOnWith L u (S j) ∧ Supports (envelope (S j)) u (S j) ∧
      let p := slope (envelope (S j)) u 0
      ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E = volume (S j) →
        (∃ φ H U, ZeroScalePair (S j) E p φ H U) ∧
        ∀ φ H U, ZeroScalePair (S j) E p φ H U →
          SurfaceInversePassage E (dualValue φ) U ∧
          (IntegrableOn id E →
            OriginalDeficit (f j) (S j) E u φ H U ∧
            let Y := gradient φ ∘ p
            let d := reducedInverseDeficit (S j) E p (dualValue φ) H U
              (fun z => (radius (envelope (S j)) u z)⁻¹)
            (∃ t, ∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) ∧
            ∀ t, (∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) →
              let F := (fun y => y-t) '' E
              Alignment.cost (S j) Y t + volume.real (symmDiff F (S j)) ^ 2 +
                (∫ y, (min 1 (infDist y (frontier (S j)))) ^ 2 ∂reducedSurface F) +
                (∫ y in symmDiff F (S j), min 1 (infDist y (frontier (S j)))) ≤ C * d) := by
  obtain ⟨C,hC,hb⟩ := h.aligned_surface hn hv hr hr' hR hc
  refine ⟨C,hC,?_⟩
  intro j
  obtain ⟨L,u,hl,hu,had⟩ := stationary_original_pair hn (h.stationarity j)
    (h.smooth j) (h.convex j)
  refine ⟨L,u,hl,hu,?_⟩
  intro p E he hvol
  obtain ⟨hex,_,hjet⟩ := had.2 E he hvol
  refine ⟨hex,?_⟩
  intro φ H U hp
  have hfin := hvol.trans_ne (h.stationarity j).1.1.measure_ne_top
  obtain ⟨hpass,hdef⟩ := hjet φ H U hp
  refine ⟨hpass.surface hn he hfin,?_⟩
  intro hi
  have h₁ := (hb j E he hvol hi).2 u L hu hl
  have h₂ := h₁.2 φ H U hp
  exact ⟨hdef hi,h₂.1,fun t ht => (h₂.2 t ht).2⟩

end OriginalFamily
end Crossing.Contact
end
