module

public import Frontier.GapReduction

@[expose] public section

/-! An obstruction to a global constant yields true transport defects on
the original bounded targets, at a scale negligible compared with α².
No displacement test, weight or quantitative rigidity is assumed. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v ε : ℝ}

theorem small_square_obstruction
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E)
    (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ (E S : Set (Model.X n)) (d : ℝ),
      Model.adm v E ∧ Bornology.IsBounded E ∧
      (Model.perimeter E).toReal ≤ (Model.perimeter K).toReal + Model.correlation g K K +
        1 * (2*v)^2 ∧
      0 < Model.asymmetry K E ∧ Model.asymmetry K E < ε ∧
      Model.gap g K E < ε * (Model.asymmetry K E)^2 ∧
      Model.body S ∧ volume S = volume K ∧
      {z | signedSupport K z ≤ -(ε * (Model.asymmetry K E)^2)} ⊆ S ∧
      S ⊆ {z | signedSupport K z ≤ ε * (Model.asymmetry K E)^2} ∧
      DefectRealized S E d ∧ 0 ≤ d ∧ d < ε * (Model.asymmetry K E)^2 := by
  rw [energy_quadratic_iff_local_gap hn hv hg hm] at h
  push Not at h
  obtain ⟨E,he,hb,ha,hgE⟩ := h ε hε.1 ε hε.1
  have hi : IntegrableOn id E :=
    (continuous_id.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hp := perimeter_le_of_square_obstruction (by omega : 1 ≤ n) hv hg hm he hi
    zero_le_one hε.2 hgE.le
  have hpos := (gap_nonneg_first_moment hn hv hg hm he hi).trans_lt hgE
  have hα : 0 < Model.asymmetry K E := by
    apply lt_of_le_of_ne (asymmetry_nonneg K E)
    intro ha0
    rw [← ha0, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hvol := he.2.2.trans hm.2.1.symm
  obtain ⟨S,d,hs,hsvol,hl,hu,hd,hlt⟩ :=
    exists_small_defect (by omega : 1 ≤ n) hv hg hm hb he.2.1 hvol hpos hgE
      ((gap_le_iff_forall_couplings hg.1 hm.1.1 he.2.1.1 hvol hi).mp le_rfl)
  exact ⟨E,S,d,he,hb,hp,hα,ha,hgE,hs,hsvol,hl,hu,hd,realized_nonneg hd,hlt⟩

end Crossing.Contact
end
