import Frontier.OriginalLayerPassage
import Frontier.OriginalTraceBound

/-! The boundary term at the chosen translation on the unregularized graph. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {M r : ℝ}
def originalLayerFactor (A B M r c : ℝ) :=
  8*A^2 + layerPairConstant A B (|M|+(r/2)⁻¹) (1/(2*c))

theorem original_layer_budget (hn : 1 ≤ n) (h : StationaryGeometry g K a)
    (hg : ConvexOn ℝ K g) (hm : ∀ y ∈ K, a - g y ≤ M)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hr : 0 < r) (hi : closedBall x r ⊆ K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : OriginalDeficit g K E u φ H U)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (w : LayerFluxWitness K (slope (envelope K) u 0) t A B) :
    let p := slope (envelope K) u 0
    let Y := gradient φ ∘ p
    let d := reducedInverseDeficit K E p (dualValue φ) H U
      (fun z => (radius (envelope K) u z)⁻¹)
    (∫ y, (w.τ y)^2 ∂μ) ≤ originalLayerFactor A B M r c *
      ((∫ z in K, min 1 (‖Y z-z-t‖^2)) + d) := by
  intro p Y d
  have hs := original_stationary_trace hn h hg hm hu hl hr hi
  have ht' := ht.exact_defect hn h.1 hu hl he hv hd.1
  have ha := (interior_slope_geometry hn h.1 hu hl).2.2.1
  have hpass := ht.layer_passage hn he hv ha hμ w
  have hg' := original_layer_integral hn h.1 hu hl hc hch ht ht' hs hA hB w.diff w.deriv
    w.agree (w.smooth.differentiable one_ne_zero) w.clip w.grad_clip w.meas
  let e := ∫ z in K, min 1 (‖Y z-z-t‖^2)
  let j := ∫ z in K, weightedInverseTrace p H (fun z => (radius (envelope K) u z)⁻¹) z
  let C := layerPairConstant A B (|M|+(r/2)⁻¹) (1/(2*c))
  have hC : 0 ≤ C := by
    unfold C layerPairConstant
    positivity
  have he₀ : 0 ≤ e := integral_nonneg fun z => le_min zero_le_one (sq_nonneg _)
  have hj : 0 ≤ j := hd.2.2.1
  have hi₀ := hd.2.1
  refine hpass.trans ((add_le_add le_rfl ((le_abs_self _).trans hg'.2)).trans ?_)
  change 8*A^2 * inverseLoss E (dualValue φ) U + C * (e+j) ≤
    (8*A^2+C) * (e+(inverseLoss E (dualValue φ) U+j))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [he₀,hj]) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith only [hi₀]) hC)

end Crossing.Contact
end
