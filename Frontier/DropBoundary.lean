module

public import Frontier.GraphPressure
public import Frontier.GraphCandidate

@[expose] public section

/-! Paper I, regularity in the original coordinates. Local graphs cover
the actual boundary. The level-set bound is on the derivative of the
outward unit normal and holds uniformly on all tangent spaces. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g : Model.X n → ℝ} {v : ℝ} {K : Set (Model.X n)}

def dropBoundary (g : Model.X n → ℝ) (K : Set (Model.X n)) : Prop :=
    (∃ r d : ℝ, 0 < r ∧ 0 < d ∧ InnerSpheres K r ∧ ∀ p ∈ frontier K,
      ∃ u, Outer K p u ∧
      let D := ball (0 : tangentSpace u) (r/4)
      let U := tangentHeight K p u
      let H := fderiv ℝ (gradient U)
      ContDiffOn ℝ 2 U D ∧
      (∀ s : ℝ, s < r/4 → ∀ β : ℝ, 0 < β → β < 1 → ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ ball (0 : tangentSpace u) s, ∀ y ∈ ball (0 : tangentSpace u) s,
          ‖H x - H y‖ ≤ M * ‖x-y‖ ^ β) ∧
      (∀ y ∈ ball p (r/4), y ∈ frontier K → ∃ w ∈ D, chartSurface K p u w = y) ∧
      ∀ w ∈ D, chartSurface K p u w ∈ frontier K ∧
        (∀ z, d*‖z‖^2 ≤ inner ℝ (H w z) z) ∧
        d*((n-1:ℕ):ℝ) ≤ traceDiv (graphSlopeFlux ∘ gradient U) w ∧
        traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
          surfacePressure K g) ∧
    (∃ r d : ℝ, 0 < r ∧ 0 < d ∧ InnerSpheres K r ∧
    ∀ x ∈ frontier K, ∃ φ : Model.X n → ℝ,
      ContDiffOn ℝ 2 φ (ball x (r/4)) ∧ φ x = 0 ∧
      (∀ y ∈ ball x (r/4), (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
      (∀ w : Model.X n, inner ℝ (Model.normal φ x) w = 0 →
        d*‖w‖^2 ≤ inner ℝ (fderiv ℝ (Model.normal φ) x w) w) ∧
      Model.divField (Model.normal φ) x + g x = surfacePressure K g) ∧
    (ContDiff ℝ ∞ g → Model.stationary g K (surfacePressure K g))

theorem convex_min_drop_boundary (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) : dropBoundary g K :=
  ⟨convex_min_boundary_classical hn hv hg hm,convex_min_positive_levels hn hv hg hm,
    convex_min_stationary hn hv hg hm⟩

end Crossing.Contact
end
