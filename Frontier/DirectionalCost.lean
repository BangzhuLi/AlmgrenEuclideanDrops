module

public import Frontier.UniformRoot
public import Frontier.InverseTrace
public import Frontier.SmoothTarget

@[expose] public section

/-! A direction-independent majorant from inverse trace and metric excess. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

theorem inverse_cost_controls {q : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    (hs : A.toLinearMap.IsSymmetric) (hu : ∀ t, 0 ≤ inner ℝ (A t) t)
    (hv : ‖v‖ ≤ 1) (hq : ‖q‖ ≤ L) :
    inner ℝ (A v) v ≤ W L ^ 3 * inverseCost q A := by
  have h := abs_inner_comp_le_trace hs hu
    (show ‖ContinuousLinearMap.id ℝ (Model.X n)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) hv hv
  rw [one_mul] at h
  exact (le_abs_self _).trans (h.trans (trace_le_W_cube_inverseCost hs hu hq))

theorem inverse_cost_positive {q : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    (hs : A.toLinearMap.IsSymmetric) (hu : ∀ t, 0 ≤ inner ℝ (A t) t) :
    0 ≤ inverseCost q A :=
  nonneg_of_mul_nonneg_right ((hu 0).trans
    (inverse_cost_controls hs hu (v := 0) (by simp) (le_refl ‖q‖))) (pow_pos (W_pos _) _)

theorem metric_root_control {q : Model.X n} {A D : Model.X n →L[ℝ] Model.X n}
    (hs : A.toLinearMap.IsSymmetric) (hu : ∀ t, 0 ≤ inner ℝ (A t) t)
    {j b a r z : ℝ} (hj : 0 ≤ j) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hvw : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : |z| ≤ M)
    (hbound : z ≠ 0 → ‖q‖ ≤ L ∧ b⁻¹ ≤ a)
    (hd : ‖D v‖ ≤ 4 * Real.sqrt (r * (j / b) * inner ℝ (A v) v) +
        2 * Real.sqrt (j / b) * ‖v‖) :
    |z * inner ℝ (D v) w| ≤ M * rootControl r (a * j) (W L ^ 3 * inverseCost q A) := by
  by_cases he : z = 0
  · rw [he, zero_mul, abs_zero]
    exact mul_nonneg hM (rootControl_nonneg _ _ _)
  obtain ⟨hq,hb⟩ := hbound he
  have hb' : j / b ≤ a * j := by
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right hb hj
  rw [abs_mul]
  apply mul_le_mul hz _ (abs_nonneg _) hM
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hd.trans ?_))
  refine le_trans (b := rootControl r (j / b) (inner ℝ (A v) v)) ?_
    (rootControl_mono hr (mul_nonneg ha hj) (hu v) hb' (inverse_cost_controls hs hu hvw hq))
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hvw)

end Crossing.Contact
end
