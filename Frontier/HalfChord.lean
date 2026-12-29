module

public import Frontier.Model
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {V : Set (Model.X n)} {Z : Model.X n → Model.X n} {B R : ℝ}

/-! Endpoint estimates for a bounded smooth vector field with
quadratic cost on small gradients and linear cost on large ones.
The argument uses the fundamental theorem on half segments. -/

def mixedSlope (Z : Model.X n → Model.X n) (x : Model.X n) : ℝ :=
  min (‖fderiv ℝ Z x‖^2) ‖fderiv ℝ Z x‖

def halfChord (x y : Model.X n) (t : ℝ) : Model.X n :=
  (1-t/2) • x + (t/2) • y

theorem mixedSlope_nonneg (Z : Model.X n → Model.X n) (x) : 0 ≤ mixedSlope Z x :=
  le_min (sq_nonneg _) (norm_nonneg _)

theorem mixedSlope_continuous (hZ : ContDiff ℝ 1 Z) : Continuous (mixedSlope Z) :=
  let h := (hZ.continuous_fderiv (by simp)).norm
  (h.pow 2).min h

private theorem halfChord_deriv (x y : Model.X n) (t : ℝ) :
    HasDerivAt (halfChord x y) ((2:ℝ)⁻¹ • (y-x)) t := by
  rw [show halfChord x y = (fun s : ℝ => x + s • ((2:ℝ)⁻¹ • (y-x))) by
    funext s; unfold halfChord; module]
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const ((2:ℝ)⁻¹ • (y-x))).const_add x

private theorem mixedSlope_young {d s : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdB : d ≤ 2*B) (hs : 0 ≤ s) :
    (2*d)*(s*R) ≤ d^2 + (R^2+4*B*R)*min (s^2) s := by
  rcases le_total (s^2) s with h | h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (d-s*R),show 0 ≤ 4*B*R*s^2 by positivity]
  · rw [min_eq_right h]
    linarith only [sq_nonneg d, show 0 ≤ R^2*s by positivity,
      mul_le_mul_of_nonneg_right hdB (mul_nonneg hs hR)]

/-- A half-chord estimate using a mixed rather than purely quadratic
gradient budget. The midpoint must have a bounded value as well. -/
theorem halfChord_square_le (hZ : ContDiff ℝ 1 Z) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {x y : Model.X n} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hzx : ‖Z x‖ ≤ B) (hzmid : ‖Z (halfChord x y 1)‖ ≤ B) :
    ‖Z (halfChord x y 1)-Z x‖^2 ≤
      (R^2+4*B*R) * ∫ t in Icc (0:ℝ) 1, mixedSlope Z (halfChord x y t) := by
  let v := (2:ℝ)⁻¹ • (y-x)
  let W := fun t => fderiv ℝ Z (halfChord x y t) v
  let e := fun t => mixedSlope Z (halfChord x y t)
  let d := ‖Z (halfChord x y 1)-Z x‖
  let I := Icc (0:ℝ) 1
  have hC : Continuous (halfChord x y) := continuous_iff_continuousAt.mpr
    fun t => (halfChord_deriv x y t).continuousAt
  have hc : Continuous W :=
    ((hZ.continuous_fderiv (by simp)).comp hC).clm_apply continuous_const
  have he : Continuous e := (mixedSlope_continuous hZ).comp hC
  have hfd (t) : HasDerivAt (Z ∘ halfChord x y) (W t) t :=
    ((hZ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (halfChord_deriv x y t)
  have heq : (∫ t in I, W t) = Z (halfChord x y 1)-Z x := by
    unfold I
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hfd t)
        (hc.intervalIntegrable 0 1)]
    simp [halfChord]
  have hnorm : d ≤ ∫ t in I, ‖W t‖ := by
    unfold d
    rw [← heq]
    exact norm_integral_le_integral_norm _
  have hv : ‖v‖ ≤ R := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [(norm_sub_le y x).trans (add_le_add hy hx)]
  have hd : 0 ≤ d := norm_nonneg _
  have hdB : d ≤ 2*B := (norm_sub_le _ _).trans ((add_le_add hzmid hzx).trans
    (by linarith))
  have hw (t) : 2*d*‖W t‖ ≤ d^2 + (R^2+4*B*R)*e t := by
    have hl := (fderiv ℝ Z (halfChord x y t)).le_opNorm v
    refine (mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (by positivity : 0 ≤ 2*d)).trans ?_
    exact mixedSlope_young hR hB hdB (norm_nonneg _)
  have hi : IntegrableOn (fun t => ‖W t‖) I volume := hc.norm.continuousOn.integrableOn_Icc
  have hi' : IntegrableOn e I volume := he.continuousOn.integrableOn_Icc
  have hi'' : IntegrableOn (fun _ => d^2) I volume := continuousOn_const.integrableOn_Icc
  have hle := integral_mono (hi.const_mul (2*d)) (hi''.add (hi'.const_mul (R^2+4*B*R))) hw
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul,integral_add hi'' (hi'.const_mul _),integral_const_mul,
    setIntegral_const,smul_eq_mul] at hle
  have hI : volume.real I = 1 := by unfold I; rw [Real.volume_real_Icc]; norm_num
  rw [hI,one_mul] at hle
  change d^2 ≤ (R^2+4*B*R) * ∫ t in I, e t
  linarith only [hle,mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2*d)]


end Crossing.Contact
end
