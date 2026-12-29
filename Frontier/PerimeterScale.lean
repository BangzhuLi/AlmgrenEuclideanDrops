module

public import Frontier.PerimeterTranslation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {r : ℝ}

private theorem divField_pre_smul {Z : Model.X n → Model.X n}
    (hz : Model.test Z univ) (r : ℝ) (x : Model.X n) :
    Model.divField (fun y => Z (r • y)) x = r * Model.divField Z (r • x) := by
  have hf := ((hz.1.differentiable (by simp)) (r • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  unfold Model.divField
  rw [show (fun y => Z (r • y)) = Z ∘ (fun y => r • y) by rfl, hf.fderiv,
    Finset.mul_sum]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, PiLp.smul_apply, smul_eq_mul]

private theorem perimeter_smul_le (hn : 1 ≤ n) (K : Set (Model.X n)) {r : ℝ}
    (hr : 0 < r) :
    Model.perimeter (r • K) ≤ ENNReal.ofReal (r ^ (n-1)) * Model.perimeter K := by
  unfold Model.perimeter Model.perimeterIn
  refine iSup_le fun Z => iSup_le fun hz => ?_
  let T : Model.X n → Model.X n := fun x => Z (r • x)
  have ht : Model.test T univ :=
    ⟨hz.1.comp (show ContDiff ℝ 1 (fun y : Model.X n => r • y) by fun_prop),
      hz.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr.ne')),
      subset_univ _, fun x => hz.2.2.2 _⟩
  have he : r ^ (n-1) * (∫ x in K, Model.divField T x) =
      ∫ x in r • K, Model.divField Z x := by
    have hf : Module.finrank ℝ (Model.X n) = n := by simp [Model.X]
    unfold T
    simp_rw [divField_pre_smul hz r]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (Model.divField Z) K hr,
      smul_eq_mul, hf, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  rw [← he, ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  exact mul_le_mul_of_nonneg_left (le_iSup_of_le T (le_iSup_of_le ht le_rfl)) bot_le

/-- The Euclidean perimeter scales in degree n-1. This also includes sets
of infinite perimeter, without measurable representative requirements. -/
theorem perimeter_smul (hn : 1 ≤ n) (K : Set (Model.X n)) {r : ℝ} (hr : 0 < r) :
    Model.perimeter (r • K) = ENNReal.ofReal (r ^ (n-1)) * Model.perimeter K := by
  refine le_antisymm (perimeter_smul_le hn K hr) ?_
  have h := perimeter_smul_le hn (r • K) (inv_pos.mpr hr)
  rw [inv_smul_smul₀ hr.ne'] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal (r ^ (n-1)) from bot_le)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one, one_mul]

end Crossing.Contact
end