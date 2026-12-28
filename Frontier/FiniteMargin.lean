import Frontier.FiniteFlux
import Frontier.FiniteInverse
import Frontier.InverseMargin
import Frontier.PerimeterLSC
import Frontier.ReducedBoundary

/-! Paper I §4.2. Keep the full local perimeter margin on a possibly
unbounded set. The cost is only assumed nonnegative almost everywhere
on the set, with no integrability or Hessian bound imposed. -/

open Set Filter MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {E D : Set (Model.X n)} {q V : Model.X n → Model.X n} {c B : ℝ}

/-- The positive divergence and all local test variations share one perimeter budget. -/
theorem traceDiv_local_margin_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hV : ContDiff ℝ 1 V)
    (hpos : ∀ᵐ x ∂volume.restrict E, 0 ≤ traceDiv V x)
    (hunit : ∀ x, ‖V x‖ ≤ 1) (hc : 0 < c) (hbound : ∀ x ∈ D, ‖V x‖ + c ≤ 1) :
    (∫⁻ x in E, ENNReal.ofReal (traceDiv V x)) +
      ENNReal.ofReal c * Model.perimeterIn E D ≤ Model.perimeter E := by
  obtain ⟨hi,_,hle⟩ := finite_volume_perimeter_exhaustion (H := traceDiv V) hn he hv
    (fun A hA hb hf => ⟨((traceDiv_continuous_C1 hV).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure, ae_mono (restrict_mono hA le_rfl) hpos,
      integral_traceDiv_le_perimeter hb hf hV hunit⟩)
  let I := ∫ x in E, traceDiv V x
  let P := (Model.perimeter E).toReal
  have hI : 0 ≤ I := integral_nonneg_of_ae hpos
  have hPI : 0 ≤ P - I := sub_nonneg.mpr hle
  have hper : Model.perimeterIn E D ≤ ENNReal.ofReal ((P-I)/c) := by
    unfold Model.perimeterIn
    refine iSup_le fun Z => iSup_le fun hz => ENNReal.ofReal_le_ofReal ?_
    have hzint : IntegrableOn (traceDiv Z) E := by
      have h := (integrable_divField_test hz).integrableOn (s := E)
      rwa [show traceDiv Z = Model.divField Z from (funext (divField_eq_traceDiv Z)).symm]
    have hsm : ContDiff ℝ 1 (c • Z) := hz.1.const_smul c
    have hnorm (x) : ‖(V + c • Z) x‖ ≤ 1 := by
      rw [Pi.add_apply, Pi.smul_apply]
      by_cases hx : x ∈ D
      · apply (norm_add_le _ _).trans
        rw [norm_smul_of_nonneg hc.le]
        exact (add_le_add le_rfl (mul_le_of_le_one_right hc.le (hz.2.2.2 x))).trans (hbound x hx)
      · have h0 : Z x = 0 := by
          by_contra h
          exact hx (hz.2.2.1 (subset_tsupport Z h))
        rw [h0, smul_zero, add_zero]
        exact hunit x
    have heq : traceDiv (V + c • Z) = fun x => traceDiv V x + c * traceDiv Z x := by
      funext x
      unfold traceDiv
      rw [fderiv_add (hV.differentiable one_ne_zero x) (hsm.differentiable one_ne_zero x),
        fderiv_const_smul (hz.1.differentiable one_ne_zero x),
        ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, smul_eq_mul]
    have hint : IntegrableOn (traceDiv (V + c • Z)) E := by
      rw [heq]
      exact hi.add (hzint.const_mul c)
    have htest := integral_traceDiv_finite (V := V + c • Z) hn he hv (hV.add hsm) hint zero_lt_one hnorm
    rw [heq, integral_add hi (hzint.const_mul c), integral_const_mul, one_mul] at htest
    apply (le_div_iff₀ hc).mpr
    simp only [divField_eq_traceDiv]
    rw [mul_comm, le_sub_iff_add_le']
    exact htest
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos]
  refine (add_le_add le_rfl (mul_le_mul_right hper _)).trans ?_
  rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne',
    ← ENNReal.ofReal_add hI hPI, add_sub_cancel]
  exact (ENNReal.ofReal_toReal he.2.ne).le

/-- No boundedness of the target, no control of the derivative at infinity. -/
theorem smooth_inverse_margin_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hq : ContDiff ℝ 1 q)
    (hpos : ∀ᵐ x ∂volume.restrict E, 0 ≤ inverseCost (q x) (fderiv ℝ q x))
    (hc : 0 < c) (hbound : ∀ x ∈ D, ‖normal (q x)‖ + c ≤ 1) :
    (∫⁻ x in E, ENNReal.ofReal (inverseCost (q x) (fderiv ℝ q x))) +
      ENNReal.ofReal c * Model.perimeterIn E D ≤ Model.perimeter E := by
  simp only [inverseCost_traceDiv hq] at hpos ⊢
  exact traceDiv_local_margin_finite hn he hv (normal_C1.comp hq) hpos
    (fun _ => (norm_normal_lt_one _).le) hc hbound

/-- The exact coefficient of the local perimeter term, including B = 0. -/
theorem normal_margin_of_norm_le {p : Model.X n} (hB : 0 ≤ B) (hp : ‖p‖ ≤ B) :
    ‖normal p‖ + (1 - B / W B) ≤ 1 := by
  have h : ‖p‖ / W p ≤ B / W B := by
    rw [div_le_div_iff₀ (W_pos p) (W_pos B)]
    apply le_of_sq_le_sq _ (mul_nonneg hB (W_pos p).le)
    rw [mul_pow, mul_pow, W_sq, W_sq, Real.norm_eq_abs, sq_abs]
    nlinarith [(sq_le_sq₀ (norm_nonneg p) hB).mpr hp]
  rw [normal, norm_smul_of_nonneg (inv_nonneg.mpr (W_pos p).le), ← div_eq_inv_mul]
  linarith

/-- For an open set D the margin controls the canonical local perimeter measure. -/
theorem smooth_inverse_margin_of_norm_le (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hq : ContDiff ℝ 1 q)
    (hpos : ∀ᵐ x ∂volume.restrict E, 0 ≤ inverseCost (q x) (fderiv ℝ q x))
    (hD : IsOpen D) (hB : 0 ≤ B) (hbound : ∀ x ∈ D, ‖q x‖ ≤ B) :
    (∫⁻ x in E, ENNReal.ofReal (inverseCost (q x) (fderiv ℝ q x))) +
      ENNReal.ofReal (1 - B / W B) * perimeterMeasure E D ≤ Model.perimeter E := by
  have hc : 0 < 1 - B / W B := by
    apply sub_pos.mpr
    apply (div_lt_one (W_pos B)).mpr
    by_contra! h
    have ha := (sq_le_sq₀ (W_pos B).le hB).mpr h
    rw [W_sq, Real.norm_eq_abs, sq_abs] at ha
    linarith
  rw [(perimeterMeasure_normal hn he hv).localMass D hD]
  exact smooth_inverse_margin_finite hn he hv hq hpos hc
    (fun x hx => normal_margin_of_norm_le hB (hbound x hx))

end Crossing.Contact
end
