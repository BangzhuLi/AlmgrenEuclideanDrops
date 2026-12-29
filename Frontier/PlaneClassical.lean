module

public import Frontier.PlanePositive

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem plane_flux_classical (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) {w : tangentSpace u} (hw : w ∈ ball 0 (r/4)) :
    let U := tangentHeight K p u
    0 < traceDiv (graphSlopeFlux ∘ gradient U) w ∧
    traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
      surfacePressure K g := by
  intro U
  let q := gradient U w
  let H := surfacePressure K g - g (chartSurface K p u w)
  have ho := ((rolling_chart hm.1 hs hp hr).2.2.2.2.1 _
    (tangentHeight_base_mem p hw)).2.2.2.2.2.2
  have hpos : 0 < H := sub_pos.mpr (convex_min_plane_pressure_positive hv hg hm ho)
  have hd := plane_graph_hasFDerivAt hv hg hm hr hs hp hw
  have hflux := ((graphSlopeFlux_contDiff.differentiable (by simp) q).hasFDerivAt.comp w hd)
  have hdim : Module.finrank ℝ (tangentSpace u) = 1 := tangentSpace_dim hp.2.1
  have hm' : fderiv ℝ (graphSlopeFlux ∘ gradient U) w =
      H • ContinuousLinearMap.id ℝ (tangentSpace u) := by
    rw [hflux.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply, line_flux_action hdim,
      _root_.smul_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    change (((Real.sqrt (1+‖q‖^2))⁻¹)^3 * ((Real.sqrt (1+‖q‖^2))^3 * H)) • y = H • y
    have hh : 0 < Real.sqrt (1+‖q‖^2) := by positivity
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
  have htr : traceDiv (graphSlopeFlux ∘ gradient U) w = H := by
    rw [traceDiv,hm']
    change LinearMap.trace ℝ (tangentSpace u) (H • LinearMap.id) = H
    rw [map_smul,LinearMap.trace_id,hdim,Nat.cast_one,smul_eq_mul,mul_one]
  rw [htr]
  exact ⟨hpos,sub_add_cancel _ _⟩

/-- The regularity and positive curvature parts of Paper I, 1.1 in
dimension two. The divergence of the graph flux is the curvature with
the outer orientation. Every boundary point is covered. -/
theorem convex_min_plane_classical (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p ∈ frontier K, ∃ u, Outer K p u ∧
      let D := ball (0 : tangentSpace u) (r/4)
      let U := tangentHeight K p u
      ContDiffOn ℝ 2 U D ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (gradient U)) D) ∧
      (ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ U D) ∧
      (∀ y ∈ ball p (r/4), y ∈ frontier K → ∃ w ∈ D, chartSurface K p u w = y) ∧
      ∀ w ∈ D, chartSurface K p u w ∈ frontier K ∧
        0 < traceDiv (graphSlopeFlux ∘ gradient U) w ∧
        traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
          surfacePressure K g := by
  obtain ⟨r,hr,hs,hall⟩ := convex_min_plane_regular hv hg hm
  obtain ⟨_,_,_,hx⟩ := convex_min_charts (by decide : 1 ≤ 2) hv hg hm
  refine ⟨r,hr,hs,?_⟩
  intro p hp
  obtain ⟨u,ho,_⟩ := hx p hp
  obtain ⟨h2,hL,_,hinf⟩ := hall p u ho
  refine ⟨u,ho,h2,hL,hinf,?_,?_⟩
  · intro y hy hy'
    exact ⟨_,chartSurface_inverse hm.1 hs ho hr hy' hy⟩
  · intro w hw
    exact ⟨(chartSurface_local (by decide) hm.1 hs ho hr).1 w hw,
      plane_flux_classical hv hg hm hr hs ho hw⟩

end Crossing.Contact
end
