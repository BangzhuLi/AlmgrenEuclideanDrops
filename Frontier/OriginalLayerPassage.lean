import Frontier.OriginalLayerTest
import Frontier.OriginalLayerIntegral
import Frontier.LayerFluxWitness

/-! The same pointwise pairing handles a nonzero variational
perimeter weight on unbounded competitors. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

theorem ZeroScalePair.layer_passage (h : ZeroScalePair K E p φ H U)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (ha : (volume.restrict K).map p ≪ volume)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ)
    (w : LayerFluxWitness K p t A B) :
    (∫ y, (w.τ y)^2 ∂μ) ≤ 8*A^2 * inverseLoss E (dualValue φ) U +
      ∫ y in E, layerGraphDensity w.τ w.s (dualValue φ) U y := by
  obtain ⟨m,hm⟩ := exists_fluxBoundary hn he hv
  have hT j := originalLayerFlux_test w.smooth (w.approx.smooth j) w.bound w.grad
    (w.approx.bound j) (w.approx.deriv j)
  have hk : Measurable (fun y => (w.τ y)^2) := w.smooth.continuous.measurable.pow_const _
  have hb (y) : |(w.τ y)^2| ≤ A^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (w.bound y) _
  have hh := h.forward_hessian.filter_mono ha.ae_le
  rw [← h.backward] at hh
  have hd := ae_of_ae_map (gradient_measurable _).aemeasurable hh
  have hp := (hd.and h.right).mono fun _ hy => And.intro hy.1.1 hy.2
  have hlim := w.approx.limit.filter_mono ha.ae_le
  rw [← h.backward] at hlim
  have hx : ∀ᵐ y ∂volume.restrict E,
      Tendsto (fun j => fluxTrace (originalLayerFlux w.τ (w.S j))
        (gradient (dualValue φ) y) y (U y)) atTop
        (𝓝 (layerGraphDensity w.τ w.s (dualValue φ) U y)) := by
    filter_upwards [ae_of_ae_map (gradient_measurable _).aemeasurable hlim] with y hy
    refine Tendsto.congr' (Eventually.of_forall fun j =>
      (originalLayerFlux_trace w.smooth (w.approx.smooth j) _ _ _).symm) ?_
    exact layerFluxDensity_tendsto tendsto_const_nhds hy.1 hy.2 tendsto_const_nhds
  have hi := flux_family_paired hn hm he hv hk hb hT
    (fun j => originalLayerFlux_boundary w.bound (w.approx.bound j)) h.convex hp
    h.inverse_hessian hx
  rw [hμ.unique (hm.first he) he,integral_map measurable_fst.aemeasurable hk.aestronglyMeasurable]
  exact hi.slack

end Crossing.Contact
end
