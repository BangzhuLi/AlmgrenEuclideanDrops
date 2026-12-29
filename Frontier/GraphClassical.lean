module

public import Frontier.AffineScales
public import Frontier.PlaneRegularity

@[expose] public section

/-! Passing from interior affine approximation of a tangent gradient to
a classical graph and the Euler equation at every point of the chart. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

section Local
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : E → F} {r : ℝ}

theorem contDiffOn_of_interior_scales
    (h : ∀ s : ℝ, s < r →
      ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ x ∈ ball (0:E) s, ∀ t, 0 < t → t ≤ ρ → ∃ A, AffineAtScale V x A C t) :
    ContDiffOn ℝ 1 V (ball 0 r) := by
  intro x hx
  obtain ⟨s,hxs,hs⟩ := exists_between (mem_ball.mp hx)
  obtain ⟨ρ,C,hρ,hC,ha⟩ := h s hs
  exact ((contDiffOn_of_affine_scales isOpen_ball hρ hC ha).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball.mpr hxs))).contDiffWithinAt

end Local

theorem traceDiv_continuousOn_C1 {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {V : T → T} {D : Set T} (ho : IsOpen D)
    (hv : ContDiffOn ℝ 1 V D) : ContinuousOn (traceDiv V) D := by
  let L : (T →L[ℝ] T) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ T).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact L.continuous.comp_continuousOn (hv.continuousOn_fderiv_of_isOpen ho le_rfl)

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r : ℝ} {p u : Model.X n}

/-- The a.e. equation extends pointwise once the gradient is C¹.
Neither a third derivative nor differentiability of the potential is needed. -/
theorem convex_min_graph_classical_of_gradient (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    (hV : ContDiffOn ℝ 1 (gradient (tangentHeight K p u)) (ball 0 (r/4))) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ContDiffOn ℝ 2 U D ∧ ∀ w ∈ D,
      traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
        surfacePressure K g ∧
      LinearMap.trace ℝ (tangentSpace u)
        ((fderiv ℝ graphSlopeFlux (gradient U w)).comp (fderiv ℝ (gradient U) w)).toLinearMap
        + g (chartSurface K p u w) = surfacePressure K g := by
  intro U D
  have hU := (tangentHeight_regular hm.1 hr hs hp).2.1
  have hc : ContDiffOn ℝ 1 (graphSlopeFlux ∘ gradient U) D :=
    (graphSlopeFlux_contDiff.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp_contDiffOn hV
  have hct := traceDiv_continuousOn_C1 isOpen_ball hc
  have hcg : ContinuousOn (g ∘ chartSurface K p u) D :=
    hg.1.locallyLipschitz.continuous.comp_continuousOn
      (chartSurface_local hn hm.1 hs hp hr).2.1.continuousOn
  have he : (fun w => traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w))
      =ᵐ[volume.restrict D] (fun _ => surfacePressure K g) := by
    filter_upwards [convex_min_graph_flux_ae hn hv hg hm hr hs hp] with w hw
    exact hw.2
  constructor
  · exact height_succ_of_gradient (k := 1) isOpen_ball
      (hU.differentiableOn one_ne_zero) (by simpa using hV)
  intro w hw
  have heq : traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
      surfacePressure K g := Measure.eqOn_of_ae_eq he (hct.add hcg) continuousOn_const
        (by rw [isOpen_ball.interior_eq]; exact subset_closure) hw
  have hd := (hV.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hw)
  refine ⟨heq,?_⟩
  rw [traceDiv,fderiv_comp w (graphSlopeFlux_contDiff.differentiable (by simp) _) hd] at heq
  exact heq

end Crossing.Contact
end
