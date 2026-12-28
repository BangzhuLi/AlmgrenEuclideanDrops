import Frontier.OriginalNearby

/-! No uniform target perimeter assumption is used for compactness. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
namespace OriginalNearby
variable {n : ℕ} {K : Set (Model.X n)} {v c M η : ℝ}

def perimeterFactor (a M c : ℝ) :=
  |layerPairConstant 0 1 (|M| + (a/2)⁻¹) (1/(2*c))|

theorem perimeter_bound (h : OriginalNearby K v c M η)
    (hn : 1 ≤ n) (hv : 0 ≤ v) (hc : 0 < c)
    {x : Model.X n} {a : ℝ} (ha : 0 < a) (hi : closedBall x a ⊆ h.S) :
    (Model.perimeter h.E).toReal ≤ h.d + perimeterFactor a M c * (v + h.d) := by
  have htrace := original_stationary_trace hn h.stationary h.convex h.bound h.supports h.lip ha hi
  have hd := h.defect hn
  have hp := original_inverse_on_graph hn h.stationary.1 h.supports h.lip hc h.chord h.pair hd htrace
  have htotal : inverseLoss h.E (dualValue h.φ) h.U + (∫ z in h.S, h.J z) = h.d := rfl
  let f := fun y => inverseCost (gradient (dualValue h.φ) y) (h.U y)
  have hf : Measurable f := (inverseCost_continuous _).measurable.comp
    ((gradient_measurable (dualValue h.φ)).prodMk h.pair.inverse_field)
  have hmap : (volume.restrict h.S).map h.forward = volume.restrict h.E :=
    h.pair.push
  have hfi : Integrable f ((volume.restrict h.S).map h.forward) := by
    rw [hmap]
    exact hd.inverse_integrable
  have hY := hfi.comp_aemeasurable (h.measurable hn)
  have hi₁ : Integrable (fun _ => (1 : ℝ)) (volume.restrict h.S) :=
    integrableOn_const h.stationary.1.1.measure_ne_top
  have hA : 0 ≤ perimeterFactor a M c := abs_nonneg _
  have hle : ∀ᵐ z ∂volume.restrict h.S,
      (f ∘ h.forward) z ≤ perimeterFactor a M c * (1 + h.J z) := by
    filter_upwards [hp,hd.nonneg] with z hz hj
    exact (le_abs_self _).trans (hz.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hj])))
  have hbound : (∫ y in h.E, f y) ≤
      perimeterFactor a M c * (v + ∫ z in h.S, h.J z) := by
    rw [← hmap,integral_map (h.measurable hn) hf.aestronglyMeasurable]
    refine (integral_mono_ae hY ((hi₁.add hd.integrable).const_mul _) hle).trans_eq ?_
    rw [integral_const_mul,integral_add' hi₁ hd.integrable]
    simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,h.mass,
      ENNReal.toReal_ofReal hv]
  have hJ : 0 ≤ (∫ z in h.S, h.J z) :=
    integral_nonneg_of_ae hd.nonneg
  have hjd : (∫ z in h.S, h.J z) ≤ h.d := by
    linarith only [htotal,hd.inverse_nonneg]
  have hbd := hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hjd) hA)
  have ht := htotal
  change (Model.perimeter h.E).toReal - (∫ y in h.E, f y) +
    (∫ z in h.S, h.J z) = h.d at ht
  linarith only [ht,hJ,hbd]

end OriginalNearby
end Crossing.Contact
end
