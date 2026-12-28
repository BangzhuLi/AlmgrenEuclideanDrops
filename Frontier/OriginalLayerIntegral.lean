import Frontier.OriginalLayerError

/-! Zero-scale comparison along the original graph for arbitrary targets. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


theorem original_layer_integral
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u 0 x)
      (fderiv ℝ (slope (envelope K) u 0) x) ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ᵐ q ∂volume, DifferentiableAt ℝ σ q)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ σ q v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (heq : ∀ x ∈ interior K, σ (slope (envelope K) u 0 x) = τ (x+t))
    (hτ : Differentiable ℝ τ)
    (h₀ : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖)
    (h₁ : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖)
    (hσm : Measurable σ) :
    let Y := gradient φ ∘ slope (envelope K) u 0
    IntegrableOn (layerGraphDensity τ σ (dualValue φ) U) E volume ∧
    |∫ y in E, layerGraphDensity τ σ (dualValue φ) U y| ≤
      layerPairConstant A B C (1/(2*c)) *
        ((∫ x in K, min 1 (‖Y x-x-t‖^2)) + ∫ x in K, J x) := by
  intro Y
  have h := original_layer_error hn hk hu hl hc hch ht hd htrace hA hB hσ hD heq hτ h₀ h₁
  have hy : AEMeasurable Y (volume.restrict K) := (gradient_measurable φ).comp_aemeasurable
    (interior_slope_geometry hn hk hu hl).2.1
  let f := layerGraphDensity τ σ (dualValue φ) U
  have hf : Measurable f := layer_graph_measurable hτ.continuous hσm ht.inverse_field
  let C₀ := layerPairConstant A B C (1/(2*c))
  have hi := trunc_displacement_integrable hk.1.measure_ne_top hy t
  have hj := (hi.add hd.integrable).const_mul C₀
  have hle : ∀ᵐ x ∂volume.restrict K, ‖f (Y x)‖ ≤ C₀ * (min 1 (‖Y x-x-t‖^2) + J x) := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    exact hx
  have hfy : Integrable (f ∘ Y) (volume.restrict K) :=
    hj.mono' (hf.comp_aemeasurable hy).aestronglyMeasurable hle
  have hmap : (volume.restrict K).map Y = volume.restrict E := ht.push
  rw [IntegrableOn,← hmap,integral_map hy hf.aestronglyMeasurable]
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hy).mpr hfy,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hfy.norm hj hle).trans_eq ?_)
  rw [integral_const_mul,integral_add' hi hd.integrable]

end Crossing.Contact
end
