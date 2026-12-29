module

public import Frontier.InverseTrace
public import Frontier.FatouDefect
public import Frontier.MarginLimit

@[expose] public section

/-! Local signed trace bounds for compositions in the target. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem local_derivative_control {q v w : Model.X n} {U D : Model.X n →L[ℝ] Model.X n}
    {φ : Model.X n → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hφ : |φ x| ≤ C) (hb : φ x ≠ 0 → ‖q‖ ≤ B)
    (hs : U.toLinearMap.IsSymmetric) (hu : ∀ z, 0 ≤ inner ℝ (U z) z)
    (hD : ‖D‖ ≤ L) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |φ x * inner ℝ (D (U v)) w| ≤ C * L * W B ^ 3 * inverseCost q U := by
  have hp := W_pos B
  by_cases h0 : φ x = 0
  · rw [h0,zero_mul,abs_zero]
    have hi : 0 ≤ inverseCost q U := by
      have ht := trace_le_W_cube_inverseCost hs hu (le_refl ‖q‖)
      have hz : 0 ≤ LinearMap.trace ℝ (Model.X n) U.toLinearMap := by
        have h := abs_inner_comp_le_trace hs hu (show ‖(0 : Model.X n →L[ℝ] Model.X n)‖ ≤ 1 by simp)
          (show ‖(0 : Model.X n)‖ ≤ 1 by simp) (show ‖(0 : Model.X n)‖ ≤ 1 by simp)
        simpa using h
      exact nonneg_of_mul_nonneg_right (hz.trans ht) (pow_pos (W_pos _) _)
    positivity
  rw [abs_mul, mul_assoc (C*L), mul_assoc C]
  exact mul_le_mul hφ ((abs_inner_comp_le_trace hs hu hD hv hw).trans
    (mul_le_mul_of_nonneg_left (trace_le_W_cube_inverseCost hs hu (hb h0)) hL))
    (abs_nonneg _) hC


end Crossing.Contact
end
