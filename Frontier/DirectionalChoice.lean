import Frontier.DirectionalSpread

/-! A single choice of the better of two scores detects displacement
from the barycenter, at first-moment regularity. -/
open Set Filter MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n → Model.X n}
    {v a : ℝ}

theorem mean_inner_score (hE : IntegrableOn id E) (hv : 0 < v)
    (hvol : volume.real E = v) (u : Model.X n) :
    (∫ z in E, inner ℝ u z) = v * inner ℝ u (Model.center E) := by
  have he := (innerSL ℝ u).integral_comp_comm hE
  change (∫ z in E, inner ℝ u z) = inner ℝ u (∫ z in E, z) at he
  rw [he,Model.center,real_inner_smul_right,← measureReal_def,hvol,mul_inv_cancel_left₀ hv.ne']

theorem score_choice_bound (hE : IntegrableOn id E) (hv : 0 < v)
    (hvol : volume.real E = v) (u y : Model.X n) :
    v * (inner ℝ u (Model.center E) +
      (|inner ℝ u (y - Model.center E)| + inner ℝ u (y - Model.center E)) / 2) ≤
        ∫ z in E, max (inner ℝ u y) (inner ℝ u z) := by
  have hfin : volume E ≠ ⊤ := by
    intro h
    simp [measureReal_def,h] at hvol
    exact hv.ne hvol
  let _ : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfin
  have hi : Integrable (fun z => inner ℝ u z) (volume.restrict E) :=
    (innerSL ℝ u).integrable_comp hE
  have hc : Integrable (fun _ => inner ℝ u y) (volume.restrict E) := integrable_const _
  have hm := hc.sup hi
  have hl := integral_mono hc hm (fun _ => le_sup_left)
  have hr := integral_mono hi hm (fun _ => le_sup_right)
  rw [setIntegral_const,hvol,smul_eq_mul] at hl
  rw [mean_inner_score hE hv hvol] at hr
  simp only [Pi.sup_apply] at hl hr
  change _ ≤ ∫ z in E, inner ℝ u y ⊔ inner ℝ u z
  rw [inner_sub_right]
  rcases le_total (inner ℝ u y) (inner ℝ u (Model.center E)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hr]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hl]

end Crossing.Contact
end
