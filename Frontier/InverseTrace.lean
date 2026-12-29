module

public import Frontier.InverseIntegral

@[expose] public section

/-! Rank-one tests of the positive Hessian and the coercive trace
bound of the graph normal. No inverse or determinant condition on the
Hessian is needed. -/
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {U D : X →L[ℝ] X} {v w p : X} {L B : ℝ}

private theorem inner_comp_le_trace (hs : U.toLinearMap.IsSymmetric)
    (hu : ∀ x, 0 ≤ inner ℝ (U x) x) (hD : ‖D‖ ≤ L) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    inner ℝ (D (U v)) w ≤ L * LinearMap.trace ℝ X U.toLinearMap := by
  let f := (innerSL ℝ w).toLinearMap.comp D.toLinearMap
  let R := f.smulRight v
  have ha (x : X) : 0 ≤ inner ℝ ((L • (1 : Module.End ℝ X) - R) x) x := by
    have hwx : |inner ℝ w (D x)| ≤ L * ‖x‖ := calc
      _ ≤ ‖w‖ * ‖D x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖D x‖ := mul_le_of_le_one_left (norm_nonneg _) hw
      _ ≤ L * ‖x‖ := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have hvx : |inner ℝ v x| ≤ ‖x‖ :=
      (abs_real_inner_le_norm v x).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
    change 0 ≤ inner ℝ (L • x - inner ℝ w (D x) • v) x
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sub_nonneg, sq, ← mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hwx hvx (abs_nonneg _) ((abs_nonneg _).trans hwx))
  have h := Crossing.MetricOT.trace_test_nonneg _ U.toLinearMap ha hs hu
  have hR : R * U.toLinearMap = (f.comp U.toLinearMap).smulRight v := rfl
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, hR,
    LinearMap.trace_smulRight, sub_nonneg] at h
  rw [real_inner_comm]
  exact h

/-- Control a matrix coefficient of D U by the first power of the trace,
including singular U and arbitrary D, without any spectral choices. -/
theorem abs_inner_comp_le_trace (hs : U.toLinearMap.IsSymmetric)
    (hu : ∀ x, 0 ≤ inner ℝ (U x) x) (hD : ‖D‖ ≤ L) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |inner ℝ (D (U v)) w| ≤ L * LinearMap.trace ℝ X U.toLinearMap := by
  refine abs_le.mpr ⟨?_, inner_comp_le_trace hs hu hD hv hw⟩
  have h := inner_comp_le_trace hs hu hD hv (w := -w) (by rwa [norm_neg])
  rw [inner_neg_right] at h
  exact neg_le.mp h

omit [FiniteDimensional ℝ X] in
/-- The radial eigenvalue of the normal derivative is W(p)⁻³.
The quadratic-form lower bound is uniform for ‖p‖ ≤ B. -/
theorem norm_sq_le_W_cube_normal_deriv (hp : ‖p‖ ≤ B) (x : X) :
    ‖x‖ ^ 2 ≤ W B ^ 3 * inner ℝ (fderiv ℝ normal p x) x := by
  have hwp := W_pos p
  have he : W p ^ 3 * inner ℝ (fderiv ℝ normal p x) x =
      W p ^ 2 * ‖x‖ ^ 2 - inner ℝ p x ^ 2 := by
    rw [(normal_deriv p).fderiv]
    change W p ^ 3 * inner ℝ ((W p)⁻¹ • Crossing.Jacobian.bend p x) x = _
    rw [real_inner_smul_left, Crossing.Jacobian.bend_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, normal, real_inner_smul_left]
    field_simp
  have hx : ‖x‖ ^ 2 ≤ W p ^ 3 * inner ℝ (fderiv ℝ normal p x) x := by
    rw [he, W_sq, add_mul, one_mul]
    have hc : inner ℝ p x ^ 2 ≤ (‖p‖ * ‖x‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ * ‖x‖)]
        exact abs_real_inner_le_norm _ _)
    rw [mul_pow] at hc
    linarith only [hc]
  have hw : W p ≤ W B := by
    rw [W, W, Real.norm_of_nonneg ((norm_nonneg p).trans hp)]
    gcongr
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwp.le hw 3)
    (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hx) (pow_pos hwp _)))

/-- On a bounded slope range the inverse cost controls the whole trace. -/
theorem trace_le_W_cube_inverseCost (hs : U.toLinearMap.IsSymmetric)
    (hu : ∀ x, 0 ≤ inner ℝ (U x) x) (hp : ‖p‖ ≤ B) :
    LinearMap.trace ℝ X U.toLinearMap ≤ W B ^ 3 * inverseCost p U := by
  have ha (x : X) : 0 ≤ inner ℝ
      ((W B ^ 3 • (fderiv ℝ normal p).toLinearMap - (1 : Module.End ℝ X)) x) x := by
    change 0 ≤ inner ℝ (W B ^ 3 • (fderiv ℝ normal p x) - x) x
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg]
    exact norm_sq_le_W_cube_normal_deriv hp x
  have h := Crossing.MetricOT.trace_test_nonneg _ U.toLinearMap ha hs hu
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, sub_nonneg] at h
  exact h

end Crossing.Contact
end
