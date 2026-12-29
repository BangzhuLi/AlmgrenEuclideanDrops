module

public import Frontier.BVCompareMass

@[expose] public section

/-! Positive local concentration from translation loss by averaging over shifts. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {r : ℝ}

theorem positive_mass_ball (hf : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hm : 0 < volume.real E) (hr : 0 < r)
    (hsmall : 2 * r * (Model.perimeter E).toReal ≤ volume.real E) :
    ∃ x ∈ E, volume.real (ball (0 : Model.X n) r) / 4 ≤ volume.real (E ∩ ball x r) := by
  let B := ball (0 : Model.X n) r
  have hb : volume B ≠ ⊤ := measure_ball_ne_top
  have hbp : 0 < volume.real B := ENNReal.toReal_pos (measure_ball_pos volume (0 : Model.X n) hr).ne' hb
  have hq := overlap_fubini (r := r) hf he.1
  have hlo : volume.real B * (volume.real E / 2) ≤ ∫ x in E, volume.real (E ∩ ball x r) := by
    rw [← hq.2.2,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const hb) hq.1 measurableSet_ball
    intro h hh
    exact le_trans (by linarith : volume.real E / 2 ≤ volume.real E - r * (Model.perimeter E).toReal)
      ((overlap_local_bound hf he hr hh hf).1 (Subset.rfl))
  by_contra! hl
  have hup : (∫ x in E, volume.real (E ∩ ball x r)) ≤ volume.real E * (volume.real B / 4) := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hq.2.1 (integrableOn_const hf) he.1 (fun x hx => (hl x hx).le)
  nlinarith [mul_pos hbp hm]

/-- A common radius and mass for all sets at fixed positive volume and bounded perimeter. -/
theorem uniform_mass_ball (n : ℕ) {m P : ℝ} (hm : 0 < m) (hP : 0 ≤ P) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ E : Set (Model.X n), Model.adm m E →
      (Model.perimeter E).toReal ≤ P → ∃ x ∈ E, c ≤ volume.real (E ∩ ball x r) := by
  let r := m / (2 * (P+1))
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 < volume.real (ball (0 : Model.X n) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Model.X n) hr).ne' measure_ball_ne_top
  refine ⟨r,_,hr,div_pos hb (show (0:ℝ) < 4 by norm_num),fun E hE he => ?_⟩
  have h : volume.real E = m := by rw [measureReal_def,hE.2.2,ENNReal.toReal_ofReal hm.le]
  have hpr : r * (2 * (P+1)) = m := div_mul_cancel₀ _ (by positivity)
  apply positive_mass_ball (hE.2.2.trans_ne ENNReal.ofReal_ne_top) hE.2.1 (h.symm ▸ hm) hr
  nlinarith [mul_le_mul_of_nonneg_left he hr.le]

end Crossing.Contact
end
