module

public import Frontier.CollarPaired
public import Frontier.WeightedPass

@[expose] public section

/-! The measured weighted displacement test for the collar field. A
geometric trace bound on the source controls the moving metric error. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

open scoped ContDiff

def weightedCollarScale (n : ℕ) (c r a C : ℝ) :=
  collarPassageScale n c r a + collarErrorScale C (W r) (W (1/(2*c))) *
    (1 + Real.sqrt 1)

theorem collar_trace_measurable (p : Model.X n → Model.X n) :
    Measurable (traceDiv (collarField ∘ p)) := by
  let X := Model.X n
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact tr.continuous.measurable.comp (measurable_fderiv ℝ _)

theorem weighted_collar_test_of_trace
    (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u δ x)
      (fderiv ℝ (slope (envelope K) u δ) x) ≤ C)
    (ha : 0 < a) (hi : closedBall x a ⊆ K)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hC : 0 ≤ C) {d : ℝ} (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d) :
    let p := slope (envelope K) u δ
    WeightedDisplacementTest K (gradient Φ ∘ p) (traceDiv (collarField ∘ p)) d
      (weightedCollarScale n c r a C) := by
  intro p
  obtain ⟨S,hS,hT,hpair⟩ :=
    collar_passage_of_chord hn hk hr ha hi hu hc hch hδ hδ' he hf ht hd
  have hr' : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hr (hi (mem_closedBall_self ha.le))))
  have hm : 0 ≤ collarPassageScale n c r a := by
    unfold collarPassageScale collarTestScale collarAmplitude
    positivity
  have hR : 0 ≤ collarErrorScale C (W r) (W (1/(2*c))) := by
    have := W_pos (1/(2*c))
    unfold collarErrorScale
    positivity
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hu hl
  have hy := (gradient_measurable Φ).comp_aemeasurable
    (hp.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet)
  have hpos := integral_nonneg_of_ae hd.nonneg
  have h₁ : inverseLoss E ψ U ≤ d := (le_add_of_nonneg_right hpos).trans_eq hdef
  have h₂ : (∫ x in K, J x) ≤ 1 * d := by
    rw [one_mul]
    exact (le_add_of_nonneg_left hd.inverse_nonneg).trans_eq hdef
  refine weighted_test_of_compensated hk.1.measure_ne_top hy (hd.inverse_nonneg.trans h₁)
    hm hR zero_le_one hd.integrable hd.nonneg h₂
    (collar_trace_measurable p).aestronglyMeasurable ?_
  intro g hg hg₀ hg₁
  have hgd (w) : ‖fderiv ℝ g w‖ ≤ 2 * Real.sqrt (g w) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using hg₁ w
  obtain ⟨_,hint,_,hslack⟩ := hpair g (hg.of_le (by simp))
    (fun w => by rw [Real.norm_of_nonneg (hg₀ _).1]; exact (hg₀ w).2)
    (fun w => (hgd w).trans (mul_le_of_le_one_right (by norm_num) (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hg₀ w).2)))
  let f := fun y => collarDensity g y (gradient ψ y) (S (gradient ψ y))
    (fderiv ℝ S (gradient ψ y)) (U y)
  have hF : Integrable f ((volume.restrict K).map (gradient Φ ∘ p)) := by
    rw [ht.push]
    exact hint
  refine ⟨f ∘ (gradient Φ ∘ p),(integrable_map_measure hF.1 hy).mp hF,?_,
    collar_paired_error hn hk hr hu hl hc hch hδ hδ' ht hd htrace hS hT hg₀ hgd⟩
  change |∫ x in K, f ((gradient Φ ∘ p) x)| ≤ _
  rw [← integral_map hy hF.1,ht.push]
  exact hslack.trans (mul_le_mul_of_nonneg_left h₁ hm)

end Crossing.Contact
end
