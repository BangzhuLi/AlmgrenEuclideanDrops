module

public import Frontier.BallSelection

@[expose] public section

/-! Exact volume prescribed in the unused part of a small ball. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

theorem exists_fill_radius (hn : 1 ≤ n) (he : MeasurableSet E)
    (hρ : 0 < ρ) (hc : 0 < volume C)
    (hle : volume C ≤ volume (Eᶜ ∩ closedBall q ρ)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ρ ∧ volume C = volume (Eᶜ ∩ closedBall q t) := by
  let F := fun r : ℝ => volume.real (Eᶜ ∩ closedBall q r)
  have h0 : F 0 = 0 := by
    apply le_antisymm _ measureReal_nonneg
    apply le_trans (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne)
    rw [Measure.addHaar_real_closedBall' volume q le_rfl]
    simp [Model.X,zero_pow (show n ≠ 0 by omega)]
  have hfin (r : ℝ) : volume (Eᶜ ∩ closedBall q r) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  have hc' := ne_top_of_le_ne_top (hfin ρ) hle
  have hp := ENNReal.toReal_pos hc.ne' hc'
  have hl : volume.real C ∈ Icc (F 0) (F ρ) :=
    ⟨h0.trans_le hp.le,ENNReal.toReal_mono (hfin _) hle⟩
  obtain ⟨t,ht,htc⟩ := intermediate_value_Icc hρ.le
    (continuous_volumeReal_inter_closedBall hn he.compl q).continuousOn hl
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,ht.2,
    (ENNReal.toReal_eq_toReal_iff' hc' (hfin t)).mp htc.symm⟩
  intro heq
  subst t
  exact hp.ne (h0.symm.trans htc)

end Crossing.Contact
end
