module

public import Frontier.AlignedCost
public import Frontier.TruncatedMinimum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Paper I §10.1, reaching the collar. A bounded smooth weight at an
arbitrary center avoids a second moment assumption on the full transport. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {u z : Model.X n}

/-- The smooth bounded displacement weight from the collar test. -/
def collarWeight (u z : Model.X n) : ℝ := ‖z-u‖ ^ 2 / (1 + ‖z-u‖ ^ 2)

theorem collarWeight_bounds (u z : Model.X n) :
    collarWeight u z ∈ Icc 0 1 ∧ collarWeight u z ≤ ‖z-u‖ ^ 2 ∧
    min 1 (‖z-u‖ ^ 2) ≤ 2 * collarWeight u z := by
  unfold collarWeight
  have h := sq_nonneg ‖z-u‖
  have hp : 0 < 1 + ‖z-u‖ ^ 2 := by positivity
  refine ⟨⟨div_nonneg h hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩,
    div_le_self h (by linarith),?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hp]
  rcases le_total 1 (‖z-u‖ ^ 2) with hr | hr
  · rw [min_eq_left hr]
    linarith
  · rw [min_eq_right hr]
    nlinarith

theorem collarWeight_contDiff (u : Model.X n) : ContDiff ℝ ∞ (collarWeight u) := by
  have h : ContDiff ℝ ∞ (fun z : Model.X n => ‖z-u‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact h.div (contDiff_const.add h) (fun _ => by positivity)

theorem collarWeight_gradient (u z : Model.X n) :
    gradient (collarWeight u) z = (2 / (1 + ‖z-u‖ ^ 2) ^ 2) • (z-u) := by
  have hr (r : ℝ) (hp : 0 < 1+r) : HasDerivAt (fun t : ℝ => t / (1+t))
      (1 / (1+r) ^ 2) r := by
    have h := (hasDerivAt_id' r).fun_div ((hasDerivAt_id' r).const_add 1) hp.ne'
    convert h using 1
    ring
  have h := (hr (‖z-u‖ ^ 2) (by positivity)).comp_hasFDerivAt z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const u).norm_sq
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : InnerProductSpace.toDual ℝ (Model.X n)
      ((2 / (1 + ‖z-u‖ ^ 2) ^ 2) • (z-u)) =
      (1 / (1 + ‖z-u‖ ^ 2) ^ 2) •
        (2 • (innerSL ℝ (z-u)).comp (ContinuousLinearMap.id ℝ (Model.X n))) := by
    ext y
    simp [two_smul]
    ring
  rw [he]
  exact h

theorem collarWeight_gradient_le (u z : Model.X n) :
    ‖gradient (collarWeight u) z‖ ≤ 2 * Real.sqrt (collarWeight u z) := by
  have hp : 1 ≤ 1 + ‖z-u‖ ^ 2 := by simp
  have hd : ‖z-u‖ / (1 + ‖z-u‖ ^ 2) ^ 2 ≤ Real.sqrt (collarWeight u z) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by simpa using pow_le_pow_right₀ hp (show 1 ≤ 2 * 2 by decide))
  rw [collarWeight_gradient,norm_smul,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hd (by norm_num)


end Crossing.Contact
end
