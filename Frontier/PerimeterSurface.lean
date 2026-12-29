module

public import Frontier.PerimeterTest
public import Frontier.SmoothGauss

@[expose] public section

/-! Calibration for the existing Euclidean BV perimeter. No surface
measure identification or finite perimeter assumption is used. -/

open Set MeasureTheory LiMath.Analysis
open scoped ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Model

variable {n : ℕ} {K E : Set (X n)} {N : X n → X n} {σ : Measure (X n)}

/-- The perimeter test on a bounded finite-perimeter competitor permits
global fields without a compact support restriction. -/
theorem integral_traceDiv_le_perimeter (he : Bornology.IsBounded E)
    (hf : finitePerimeter E) {V : X n → X n} (hv : ContDiff ℝ 1 V)
    (hb : ∀ x, ‖V x‖ ≤ 1) :
    (∫ x in E, traceDiv V x) ≤ (perimeter E).toReal := by
  exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).mp (perimeter_test_bounded he hv hb)

/-- Recover the exact variational perimeter in the model from the ordinary
divergence theorem and a smooth unit normal on the supporting boundary. -/
theorem perimeter_eq_surface_of_gauss (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hN : ContDiff ℝ 1 N)
    (ho : ∀ y v, Outer K y v → N y = v) (hσ : σ (skin K) < ∞)
    (hG : GaussLaw K N volume σ) :
    perimeter K = σ (skin K) := by
  have hu (y : X n) (hy : y ∈ skin K) : ‖N y‖ = 1 := by
    obtain ⟨v,hv⟩ := hy
    rw [ho _ _ hv]
    exact hv.2.1
  have hflux (V : X n → X n) (hv : ContDiff ℝ 1 V) :
      (∫ x in K, traceDiv V x) = ∫ y in skin K, inner ℝ (N y) (V y) ∂σ :=
    (hG V (hv.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk)).2.2
  apply le_antisymm
  · unfold perimeter perimeterIn
    refine iSup_le fun V => iSup_le fun ht => ?_
    simp only [divField_eq_traceDiv, hflux V ht.1]
    rw [ENNReal.ofReal_le_iff_le_toReal hσ.ne]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have h : ‖∫ y in skin K, inner ℝ (N y) (V y) ∂σ‖ ≤ 1 * σ.real (skin K) := by
      apply norm_setIntegral_le_of_norm_le_const hσ
      intro y hy
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hu _ hy, one_mul]
      exact ht.2.2.2 _
    simpa only [one_mul,Measure.real] using h
  · obtain ⟨V,hv,hb,hfix⟩ := calibrate_normal hN
    have h := perimeter_test_bounded hk.isBounded hv hb
    have hS : MeasurableSet (skin K) := by
      rw [skin_eq_frontier hk.isClosed hc hi]
      exact isClosed_frontier.measurableSet
    have he : (fun y => inner ℝ (N y) (V y)) =ᵐ[σ.restrict (skin K)] (fun _ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem hS] with y hy
      rw [hfix _ (hu y hy), real_inner_self_eq_norm_sq, hu y hy, one_pow]
    rw [hflux V hv,integral_congr_ae he,setIntegral_const,smul_eq_mul,mul_one,
      Measure.real,ENNReal.ofReal_toReal hσ.ne] at h
    exact h

end Crossing.Contact
end
