module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The graph area integrand and the derivative of its normal field. -/
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X]

def W (v : X) := Real.sqrt (1 + ‖v‖^2)

theorem W_pos (v : X) : 0 < W v := Real.sqrt_pos.mpr (by positivity)

theorem W_sq (v : X) : W v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)

variable [InnerProductSpace ℝ X]

def normal (v : X) := (W v)⁻¹ • v

def bend (v : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (innerSL ℝ (normal v)).smulRight (normal v)

theorem norm_normal_lt_one (v : X) : ‖normal v‖ < 1 := by
  have hv := W_pos v
  rw [normal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_lt_iff₀ hv, mul_one]
  nlinarith [W_sq v]

theorem bend_apply (v x : X) :
    bend v x = x - inner ℝ (normal v) x • normal v := rfl

private theorem W_deriv (v : X) : HasFDerivAt W (innerSL ℝ (normal v)) v := by
  have h : HasFDerivAt W ((1 / (2 * W v)) • (2 • innerSL ℝ v)) v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1 : ℝ)).sqrt
      (by dsimp; positivity)
  convert h using 1
  ext x
  rw [two_smul, smul_apply, add_apply,
    smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply, normal, real_inner_smul_left]
  have hv := W_pos v
  field_simp
  ring

theorem W_gradient [FiniteDimensional ℝ X] (v : X) :
    HasGradientAt W (normal v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact W_deriv v

theorem normal_deriv (v : X) :
    HasFDerivAt normal ((W v)⁻¹ • bend v) v := by
  have hi : HasFDerivAt (fun y : X => (W y)⁻¹)
      ((-(W v ^ 2)⁻¹) • (innerSL ℝ (normal v))) v :=
    (hasDerivAt_inv (W_pos v).ne').comp_hasFDerivAt v (W_deriv v)
  have hd := hi.smul (hasFDerivAt_id (𝕜 := ℝ) v)
  change HasFDerivAt normal _ v at hd
  convert hd using 1
  ext x
  change (W v)⁻¹ • bend v x =
    (W v)⁻¹ • x + (-(W v ^ 2)⁻¹ * inner ℝ (normal v) x) • v
  rw [bend_apply, smul_sub, sub_eq_add_neg]
  apply congrArg ((W v)⁻¹ • x + ·)
  simp only [normal, smul_smul, ← neg_smul, ← inv_pow]
  congr 1
  ring

theorem bend_symm (v : X) : (bend v).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (bend v x) y = inner ℝ x (bend v y)
  rw [bend_apply, bend_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (normal v) x, mul_comm]

theorem bend_nonneg (v x : X) : 0 ≤ inner ℝ (bend v x) x := by
  have h : |inner ℝ (normal v) x| ≤ ‖x‖ := calc
    _ ≤ ‖normal v‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_normal_lt_one v).le (norm_nonneg _)
    _ = ‖x‖ := one_mul _
  rw [bend_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← sq, sub_nonneg]
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x)])

theorem bend_inverse (v x : X) : bend v (x + inner ℝ v x • v) = x := by
  have hv := W_pos v
  have h : inner ℝ (normal v) (x + inner ℝ v x • v) • normal v = inner ℝ v x • v := by
    rw [normal, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, smul_smul]
    congr 1
    have he : inner ℝ v x + inner ℝ v x * ‖v‖ ^ 2 = inner ℝ v x * (W v)^2 := by
      rw [W_sq]
      ring
    rw [he]
    field_simp
  rw [bend_apply, h, add_sub_cancel_right]

end Crossing.Jacobian
