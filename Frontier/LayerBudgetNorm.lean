module

public import Frontier.CollarJetBound

@[expose] public section

/-! Support budget for the one-sided passage test of the boundary layer. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


theorem layer_budget_gap {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ A) (hs : |s| ≤ A * (1-r^2)) (hC : 8*A^2 ≤ C) :
    (t-s)^2 ≤ C ∧ t^2 + (C-(t-s)^2) * r ≤ C := by
  have hA := (abs_nonneg _).trans ht
  have hs' := hs.trans (mul_le_of_le_one_right hA (by linarith only [sq_nonneg r]))
  have hm : |t-s| ≤ 2*A := (abs_sub _ _).trans (by linarith only [ht,hs'])
  have ht' : t^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hprod : t*s ≤ A * (A*(1-r^2)) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht hs (abs_nonneg _) hA)
  have hprod' : r*(t*s) ≤ A^2*(1-r^2) := by
    have hh := mul_le_mul_of_nonneg_left hprod hr.1
    have hh' := mul_le_of_le_one_left ((abs_nonneg _).trans hs) hr.2
    linarith only [hh,mul_le_mul_of_nonneg_left hh' hA]
  constructor
  · have he := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at he
    linarith only [he,hC,sq_nonneg A]
  · have hr' := sub_nonneg.mpr hr.2
    linarith only [mul_le_mul_of_nonneg_right ht' hr',
      mul_le_mul_of_nonneg_right hC hr',hprod',mul_nonneg hr.1 (sq_nonneg s),
      mul_nonneg (sq_nonneg A) hr',mul_nonneg (sq_nonneg A) (sq_nonneg (1-r))]

theorem layer_budget_norm (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ t^2)
    (ht : |t| ≤ A) (hs : |s| ≤ A * (1-‖z‖^2)) (hC : 8*A^2 ≤ C) :
    ‖v + (C-(t-s)^2) • z‖ ≤ C := by
  obtain ⟨h₁,h₂⟩ := layer_budget_gap ⟨norm_nonneg z,hz⟩ ht hs hC
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  exact (add_le_add_left hv _).trans h₂

end Crossing.Contact
end
