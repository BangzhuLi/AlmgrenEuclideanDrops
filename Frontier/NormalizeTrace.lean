module

public import Frontier.NormalTrace

@[expose] public section

/-! Pointwise divergence under normalization of a nonvanishing field.
Only differentiability at the evaluation point is required. -/
open Filter LiMath.Analysis
open scoped Topology
noncomputable section

namespace Crossing.Contact

/-- The normal-normal entry must be removed from the full trace before division
by the length. No symmetry of the derivative is required. -/
theorem normalized_traceDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : E → E} {x : E}
    (hw : W x ≠ 0) (hd : DifferentiableAt ℝ W x) :
    ‖W x‖ * traceDiv (fun y => ‖W y‖⁻¹ • W y) x =
      traceDiv W x - inner ℝ (‖W x‖⁻¹ • W x) (fderiv ℝ W x (‖W x‖⁻¹ • W x)) := by
  let f := fun y => ‖W y‖
  let V := fun y => ‖W y‖⁻¹ • W y
  have hf : DifferentiableAt ℝ f x := hd.norm ℝ hw
  have hv : DifferentiableAt ℝ V x := (hf.inv (norm_ne_zero_iff.mpr hw)).smul hd
  have hu : ∀ᶠ y in 𝓝 x, ‖V y‖ = 1 := by
    filter_upwards [hd.continuousAt.eventually_ne hw] with y hy
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he : (fun y => f y • V y) = W := by
    funext y
    by_cases hy : W y = 0
    · simp [V, hy]
    · dsimp only [f, V]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  have hD := (hf.hasFDerivAt.fun_smul hv.hasFDerivAt).fderiv
  rw [he] at hD
  have htr : traceDiv W x = f x * traceDiv V x + fderiv ℝ f x (V x) := by
    rw [traceDiv, hD]
    change LinearMap.trace ℝ E
      (f x • (fderiv ℝ V x).toLinearMap + (fderiv ℝ f x).toLinearMap.smulRight (V x)) = _
    rw [map_add, map_smul, LinearMap.trace_smulRight]
    rfl
  have hn : inner ℝ (V x) (fderiv ℝ W x (V x)) = fderiv ℝ f x (V x) := by
    rw [hD]
    change inner ℝ (V x) (f x • fderiv ℝ V x (V x) + fderiv ℝ f x (V x) • V x) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      unit_derivative_tangent hv.hasFDerivAt hu, real_inner_self_eq_norm_sq,
      hu.self_of_nhds, one_pow, mul_zero, zero_add, mul_one]
  change f x * traceDiv V x = traceDiv W x - inner ℝ (V x) (fderiv ℝ W x (V x))
  rw [htr, hn, add_sub_cancel_right]

variable {n : ℕ} {W : Model.X n → Model.X n} {x : Model.X n}

theorem normalized_div_field (hw : W x ≠ 0) (hd : DifferentiableAt ℝ W x) :
    ‖W x‖ * Model.divField (fun y => ‖W y‖⁻¹ • W y) x =
      Model.divField W x - inner ℝ (‖W x‖⁻¹ • W x) (fderiv ℝ W x (‖W x‖⁻¹ • W x)) := by
  rw [divField_eq_traceDiv, divField_eq_traceDiv]
  exact normalized_traceDiv hw hd

/-- Explicit scalar error after dividing by the length. The three inputs
respectively control the unnormalized trace, the removed normal-normal term,
and the discrepancy between the length and one. -/
theorem normalized_div_field_error {a ε δ η m : ℝ} (hd : DifferentiableAt ℝ W x)
    (hm : 0 < m) (hl : m ≤ ‖W x‖)
    (ht : |Model.divField W x - a| ≤ ε)
    (hn : |inner ℝ (‖W x‖⁻¹ • W x) (fderiv ℝ W x (‖W x‖⁻¹ • W x))| ≤ δ)
    (he : |1 - ‖W x‖| ≤ η) :
    |Model.divField (fun y => ‖W y‖⁻¹ • W y) x - a| ≤ (ε + δ + η * |a|) / m := by
  let V := fun y => ‖W y‖⁻¹ • W y
  let q := inner ℝ (V x) (fderiv ℝ W x (V x))
  have hw := norm_pos_iff.mp (lt_of_lt_of_le hm hl)
  have hid : ‖W x‖ * Model.divField V x = Model.divField W x - q :=
    normalized_div_field hw hd
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  calc
    m * |Model.divField V x - a|
        ≤ ‖W x‖ * |Model.divField V x - a| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = |‖W x‖ * (Model.divField V x - a)| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = |(Model.divField W x - a) + (-q) + (1 - ‖W x‖) * a| := by
      rw [mul_sub, hid]
      congr 1
      ring
    _ ≤ |(Model.divField W x - a) + (-q)| + |(1 - ‖W x‖) * a| := abs_add_le _ _
    _ ≤ ε + δ + η * |a| := by
      apply add_le_add
      · refine (abs_add_le _ _).trans (add_le_add ht ?_)
        rw [abs_neg]
        exact hn
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end Crossing.Contact
