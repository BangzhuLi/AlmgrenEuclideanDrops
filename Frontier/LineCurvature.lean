module

public import Frontier.LineRegularity

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

section
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ T] in
theorem line_flux_action (h : Module.finrank ℝ T = 1) (z y : T) :
    fderiv ℝ graphSlopeFlux z y = ((Real.sqrt (1+‖z‖^2))⁻¹)^3 • y := by
  by_cases hz : z = 0
  · simp [hz, graphSlopeFlux_fderiv]
  obtain ⟨c,rfl⟩ : ∃ c : ℝ, c • z = y := by
    apply Submodule.mem_span_singleton.mp
    rw [(finrank_eq_one_iff_of_nonzero z hz).mp h]
    trivial
  rw [map_smul,graphSlopeFlux_fderiv,real_inner_self_eq_norm_sq,← sub_smul,smul_comm]
  have he : (Real.sqrt (1 + ‖z‖^2))⁻¹ -
      ((Real.sqrt (1 + ‖z‖^2))⁻¹)^3 * ‖z‖^2 =
      ((Real.sqrt (1 + ‖z‖^2))⁻¹)^3 := by
    have hp : 0 < Real.sqrt (1 + ‖z‖^2) := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [he]

theorem line_flux_trace (h : Module.finrank ℝ T = 1) (z : T)
    (D : T →L[ℝ] T) (p : ℝ)
    (H : LinearMap.trace ℝ T ((fderiv ℝ graphSlopeFlux z).comp D).toLinearMap = p) :
    D = ((Real.sqrt (1+‖z‖^2))^3 * p) • ContinuousLinearMap.id ℝ T := by
  have he := one_dimensional_trace_eq h ((fderiv ℝ graphSlopeFlux z).comp D)
  rw [H] at he
  have hp : 0 < Real.sqrt (1+‖z‖^2) := by positivity
  ext y
  have hy := DFunLike.congr_fun he y
  rw [ContinuousLinearMap.comp_apply, line_flux_action h, _root_.smul_apply,
    ContinuousLinearMap.id_apply] at hy
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, mul_smul, ← hy, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_smul]

end

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

def planeGraphCurvature (K : Set (Model.X 2)) (g : Model.X 2 → ℝ)
    (p u : Model.X 2) (w : tangentSpace u) : ℝ :=
  (Real.sqrt (1+‖gradient (tangentHeight K p u) w‖^2))^3 *
    (surfacePressure K g - g (chartSurface K p u w))

theorem planeGraphCurvature_continuous (hg : Model.potential g) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u) :
    ContinuousOn (planeGraphCurvature K g p u) (ball 0 (r/4)) := by
  have hU := (tangentHeight_regular hk hr hs hp).2.2.2.2.continuousOn
  have hS := (chartSurface_local (by decide) hk hs hp hr).2.1.continuousOn
  have hG := hg.1.locallyLipschitz.continuous.comp_continuousOn hS
  exact ((continuousOn_const.add (hU.norm.pow 2)).sqrt.pow 3).mul
    (continuousOn_const.sub hG)

theorem plane_graph_hasFDerivAt (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) {w : tangentSpace u} (hw : w ∈ ball 0 (r/4)) :
    HasFDerivAt (gradient (tangentHeight K p u))
      (planeGraphCurvature K g p u w • ContinuousLinearMap.id ℝ (tangentSpace u)) w := by
  have hdim : Module.finrank ℝ (tangentSpace u) = 1 := tangentSpace_dim hp.2.1
  refine line_derivative_upgrade hdim (tangentHeight_regular hm.1 hr hs hp).2.2.2.2
    (planeGraphCurvature_continuous hg hm.1 hr hs hp) ?_ hw
  filter_upwards [convex_min_graph_strong_ae (by decide : 1 ≤ 2) hv hg hm hr hs hp]
    with z hz
  have hd := hz.1.hasFDerivAt
  rw [line_flux_trace hdim _ _ _ (eq_sub_of_add_eq hz.2)] at hd
  exact hd

end Crossing.Contact
end
