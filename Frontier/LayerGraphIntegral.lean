module

public import Frontier.LayerGraph
public import Frontier.OuterPair

@[expose] public section

/-! Integrated displacement error from the paired graph. No singular
part is replaced by its pointwise derivative. This estimate concerns
the regular integral after compensated passage. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


theorem layer_graph_measurable (hτ : Continuous τ) (hσ : Measurable σ) (hU : Measurable U) :
    Measurable (layerGraphDensity τ σ ψ U) := by
  have h := gradient_measurable ψ
  have hz := (normal_C1.continuous.measurable.comp h)
  have ht := hτ.measurable.sub (hσ.comp h)
  have hc := (inverseCost_continuous _).measurable.comp (h.prodMk hU)
  have hd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
      {D : Model.X n → X →L[ℝ] Y} {f : Model.X n → X}
      (hd : Measurable D) (hf : Measurable f) : Measurable (fun y => D y (f y)) :=
    (show Continuous (fun p : (X →L[ℝ] Y) × X => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp (hd.prodMk hf)
  exact ((ht.pow_const 2).mul hc).add ((measurable_const.mul ht).mul
    ((hd (measurable_fderiv ℝ τ) hz).sub
      (hd ((measurable_fderiv ℝ σ).comp h) (hd hU hz))))

theorem layer_graph_integral
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u δ x)
      (fderiv ℝ (slope (envelope K) u δ) x) ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ᵐ q ∂volume, DifferentiableAt ℝ σ q)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ σ q v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (heq : ∀ x ∈ interior K, σ (slope (envelope K) u δ x) = τ (x+t))
    (hτ : Differentiable ℝ τ)
    (h₀ : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖)
    (h₁ : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖)
    (hσm : Measurable σ) :
    let Y := gradient Φ ∘ slope (envelope K) u δ
    IntegrableOn (layerGraphDensity τ σ ψ U) E volume ∧
    |∫ y in E, layerGraphDensity τ σ ψ U y| ≤
      layerPairConstant A B C (W (1/(2*c))) *
        ((∫ x in K, min 1 (‖Y x-x-t‖^2)) + ∫ x in K, J x) := by
  intro Y
  have h := layer_graph_error hn hk hu hl hc hch hδ hδ' ht hd htrace hA hB hσ hD heq hτ h₀ h₁
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hu hl
  have hy : AEMeasurable Y (volume.restrict K) := (gradient_measurable Φ).comp_aemeasurable
    (hp.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet)
  let f := layerGraphDensity τ σ ψ U
  have hf : Measurable f := layer_graph_measurable hτ.continuous hσm ht.inverse_hessian.1
  let C₀ := layerPairConstant A B C (W (1/(2*c)))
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
