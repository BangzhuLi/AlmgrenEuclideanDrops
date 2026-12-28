import Frontier.FiniteInverse
import Frontier.InverseMargin
import Frontier.ReducedExact

/-! Paper I §4.2. The spatial cutoff is removed before passing to any
limit in the slope field. Surface measure has the same plane normalization
and outward normal as the reduced-boundary Gauss formula. -/

open Set MeasureTheory LiMath.Analysis
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {n : ℕ} {E : Set (Model.X n)} {q : Model.X n → Model.X n}

/-- Smooth inverse loss, with both integrals justified on arbitrary
finite-volume targets. Positivity is needed only almost everywhere in E. -/
theorem smooth_inverse_surface_loss (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hq : ContDiff ℝ 1 q)
    (hpos : ∀ᵐ x ∂volume.restrict E, 0 ≤ inverseCost (q x) (fderiv ℝ q x)) :
    IntegrableOn (fun x => inverseCost (q x) (fderiv ℝ q x)) E ∧
    Integrable (fun x => 1 - inner ℝ (outerNormal E x) (normal (q x))) (reducedSurface E) ∧
    (∀ᵐ x ∂reducedSurface E, 0 ≤ 1 - inner ℝ (outerNormal E x) (normal (q x))) ∧
    (Model.perimeter E).toReal - (∫ x in E, inverseCost (q x) (fderiv ℝ q x)) =
      ∫ x, 1 - inner ℝ (outerNormal E x) (normal (q x)) ∂reducedSurface E := by
  rw [← perimeter_eq_reducedSurface hn he hv]
  simp only [inverseCost_traceDiv hq] at hpos ⊢
  let V := normal ∘ q
  have hV : ContDiff ℝ 1 V := normal_C1.comp hq
  have hunit (x) : ‖V x‖ ≤ 1 := (norm_normal_lt_one _).le
  obtain ⟨hi,_,_⟩ := finite_volume_perimeter_exhaustion (H := traceDiv V) hn he hv
    (fun A hA hb hf => ⟨((traceDiv_continuous_C1 hV).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure, ae_mono (Measure.restrict_mono hA le_rfl) hpos,
      integral_traceDiv_le_perimeter hb hf hV hunit⟩)
  have hN := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨hN.localMass.total.trans_lt he.2⟩
  have hb : ∀ᵐ x ∂perimeterMeasure E, ‖inner ℝ (outerNormal E x) (V x)‖ ≤ 1 := by
    filter_upwards [hN.unit] with x hx
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx, one_mul]
    exact hunit x
  have hI : Integrable (fun x => inner ℝ (outerNormal E x) (V x)) (perimeterMeasure E) :=
    (integrable_const (1:ℝ)).mono'
      ((show Continuous (fun z : Model.X n × Model.X n => inner ℝ z.1 z.2)
        from continuous_fst.inner continuous_snd).measurable.comp
        (hN.measurable.prodMk hV.continuous.measurable)).aestronglyMeasurable hb
  refine ⟨hi, (integrable_const (1:ℝ)).sub hI, ?_, ?_⟩
  · filter_upwards [hb] with x hx
    exact sub_nonneg.mpr ((le_abs_self _).trans hx)
  change (Model.perimeter E).toReal - (∫ x in E, traceDiv V x) =
    ∫ x, 1 - inner ℝ (outerNormal E x) (V x) ∂perimeterMeasure E
  rw [integral_sub (integrable_const _) hI, integral_const, Measure.real, hN.localMass.total,
    smul_eq_mul, mul_one, hN.gauss V hV ⟨1,hunit⟩ hi]

/-- The regularized identity in nonnegative extended integrals, ready for Fatou. -/
theorem smooth_inverse_surface_budget (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hq : ContDiff ℝ 1 q)
    (hpos : ∀ᵐ x ∂volume.restrict E, 0 ≤ inverseCost (q x) (fderiv ℝ q x)) :
    (∫⁻ x in E, ENNReal.ofReal (inverseCost (q x) (fderiv ℝ q x))) +
      (∫⁻ x, ENNReal.ofReal (1 - inner ℝ (outerNormal E x) (normal (q x))) ∂reducedSurface E) =
        Model.perimeter E := by
  obtain ⟨hi,hI,hb,heq⟩ := smooth_inverse_surface_loss hn he hv hq hpos
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, ← ofReal_integral_eq_lintegral_ofReal hI hb,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hpos) (integral_nonneg_of_ae hb), ← heq,
    add_sub_cancel, ENNReal.ofReal_toReal he.2.ne]

end Crossing.Contact
end
