module

public import Frontier.GraphFrozenData
public import Frontier.GraphClassical
public import Frontier.FrozenAffine

@[expose] public section

/-! Classical tangent charts in all dimensions. The frozen mean argument
gives a polynomial 1/3-Hölder modulus of the Hessian on interior balls. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r s : ℝ} {p u : Model.X n}

theorem convex_min_graph_affine (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) (hs : s < r/4) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ x ∈ ball (0 : tangentSpace u) s,
      ∀ t, 0 < t → t ≤ ρ → ∃ A, AffineAtScale (gradient (tangentHeight K p u)) x A C t := by
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_mean_of_radius hn hv hg hm hr hi
  obtain ⟨hl,b,hb,hb'⟩ := h p u hp
  refine frozen_affine_uniform hs hl hb hB.le ?_
  intro x hx
  obtain ⟨_,hD,hN,hc,hf⟩ := hb' x hx
  exact ⟨_,hD,hN,hc,hf⟩

theorem convex_min_graph_hessian_modulus (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) (hs : s < r/4) :
    let H := fderiv ℝ (gradient (tangentHeight K p u))
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ x ∈ ball (0 : tangentSpace u) s,
      ∀ y ∈ ball (0 : tangentSpace u) s, ∀ t : ℝ, 0 < t → t ≤ δ → ‖y-x‖ ≤ t^3 →
        ‖H x - H y‖ ≤ B*t := by
  intro H
  obtain ⟨ρ,C,hρ,hC,ha⟩ := convex_min_graph_affine hn hv hg hm hr hi hp hs
  refine ⟨ρ/2,1584*C,by positivity,by positivity,?_⟩
  intro x hx y hy t ht htδ hxy
  exact fderiv_oscillation_of_affine_scales hρ hC ha hx hy ht
    (by linarith only [htδ]) hxy

theorem convex_min_graph_gradient_C1 (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    ContDiffOn ℝ 1 (gradient (tangentHeight K p u)) (ball 0 (r/4)) :=
  contDiffOn_of_interior_scales fun _ => convex_min_graph_affine hn hv hg hm hr hi hp

theorem convex_min_graph_classical_of_radius (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ContDiffOn ℝ 2 U D ∧ ∀ w ∈ D,
      traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
        surfacePressure K g ∧
      LinearMap.trace ℝ (tangentSpace u)
        ((fderiv ℝ graphSlopeFlux (gradient U w)).comp (fderiv ℝ (gradient U) w)).toLinearMap
        + g (chartSurface K p u w) = surfacePressure K g :=
  convex_min_graph_classical_of_gradient hn hv hg hm hr hi hp
    (convex_min_graph_gradient_C1 hn hv hg hm hr hi hp)

/-- All tangent heights on the same positive radius are C² and satisfy
the prescribed curvature equation in both pointwise forms. -/
theorem convex_min_graph_classical (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let D := ball (0 : tangentSpace u) (r/4)
      ContDiffOn ℝ 2 U D ∧ ∀ w ∈ D,
        traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
          surfacePressure K g ∧
        LinearMap.trace ℝ (tangentSpace u)
          ((fderiv ℝ graphSlopeFlux (gradient U w)).comp (fderiv ℝ (gradient U) w)).toLinearMap
          + g (chartSurface K p u w) = surfacePressure K g := by
  obtain ⟨r,hr,hi⟩ := convex_min_rolling hn hv hg hm
  exact ⟨r,hr,hi,fun _ _ hp => convex_min_graph_classical_of_radius hn hv hg hm hr hi hp⟩

end Crossing.Contact
end
