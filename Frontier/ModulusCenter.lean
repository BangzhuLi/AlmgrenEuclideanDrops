module

public import Frontier.ModulusCost
public import Frontier.ModulusTranslate
public import Frontier.ModulusFlat

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {m v : ℝ}

theorem centered_inner_integral_zero (hk : IsCompact K) (hvol : 0 < volume.real K)
    (a : Model.X n) :
    (∫ x in K, inner ℝ a (x - Model.center K)) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hi : IntegrableOn (fun x : Model.X n => x) K volume :=
    continuous_id.continuousOn.integrableOn_compact hk
  have hi' : IntegrableOn (fun x => x - Model.center K) K volume :=
    hi.sub (integrable_const _)
  have hz : (∫ x in K, x - Model.center K) = 0 := by
    rw [integral_sub hi (integrable_const _), setIntegral_const, Model.center, smul_smul,
      ← Measure.real, mul_inv_cancel₀ hvol.ne', one_smul, sub_self]
  change (∫ x in K, (innerSL ℝ a) (x - Model.center K)) = 0
  rw [(innerSL ℝ a).integral_comp_comm hi', hz, map_zero]

/-- Centering is essential for the translation law with no linear term. -/
theorem centered_quadratic_translate (hk : IsCompact K) (hvol : 0 < volume.real K)
    (a : Model.X n) :
    (∫ x in K, ‖(x+a)-Model.center K‖^2) =
      (∫ x in K, ‖x-Model.center K‖^2) + volume.real K * ‖a‖^2 := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hi : IntegrableOn (fun x => ‖x-Model.center K‖^2) K volume :=
    (show Continuous (fun x => ‖x-Model.center K‖^2) by fun_prop).continuousOn.integrableOn_compact hk
  have hj : IntegrableOn (fun x => inner ℝ a (x-Model.center K)) K volume :=
    (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact hk
  have hs : IntegrableOn (fun x => ‖x-Model.center K‖^2 + 2 * inner ℝ a (x-Model.center K)) K volume :=
    hi.add (hj.const_mul 2)
  have hp (x : Model.X n) : ‖(x+a)-Model.center K‖^2 =
      ‖x-Model.center K‖^2 + 2 * inner ℝ a (x-Model.center K) + ‖a‖^2 := by
    rw [show (x+a)-Model.center K = (x-Model.center K)+a by abel,
      norm_add_sq_real, real_inner_comm a]
  simp_rw [hp]
  rw [integral_add hs (integrable_const _), integral_add hi (hj.const_mul 2),
    integral_const_mul, centered_inner_integral_zero hk hvol, mul_zero, add_zero,
    setIntegral_const, smul_eq_mul]

theorem modulusResidual_translation_difference (hg : Continuous g) (hk : IsCompact K)
    (hvol : 0 < volume.real K) (m : ℝ) (a : Model.X n) :
    (∫ x in K, modulusResidual g m (Model.center K) (x+a)) -
        (∫ x in K, modulusResidual g m (Model.center K) x) =
      (∫ x in K, g (x+a)) - (∫ x in K, g x) - m/2 * (volume.real K * ‖a‖^2) := by
  have hi : IntegrableOn (fun x => g (x+a)) K volume :=
    (hg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk
  have hj : IntegrableOn (fun x => m/2 * ‖x-Model.center K‖^2) K volume :=
    (show Continuous (fun x => m/2 * ‖x-Model.center K‖^2) by fun_prop).continuousOn.integrableOn_compact hk
  have ht : IntegrableOn (fun x => m/2 * ‖(x+a)-Model.center K‖^2) K volume :=
    (show Continuous (fun x => m/2 * ‖(x+a)-Model.center K‖^2) by fun_prop).continuousOn.integrableOn_compact hk
  unfold modulusResidual
  rw [integral_sub hi ht, integral_sub (hg.continuousOn.integrableOn_compact hk) hj,
    integral_const_mul, integral_const_mul, centered_quadratic_translate hk hvol]
  ring

end Crossing.Contact
end
