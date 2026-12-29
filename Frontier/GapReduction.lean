module

public import Frontier.GapSeparation

@[expose] public section

/-! Reduce the uniform rate to bounded competitors arbitrarily close to the
translation orbit. Only this direction needs qualitative separation.
No uniform diameter bound on the competitors is imposed. -/
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v ε : ℝ}

theorem energy_quadratic_away
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      ε ≤ Model.asymmetry K E →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  obtain ⟨c,hc,h⟩ := gap_quadratic_away hn hv hg hm hε
  refine ⟨c,hc,?_⟩
  intro E he hE hfar
  rcases eq_or_lt_of_le (le_top : Model.energy g E ≤ ⊤) with ht | hf
  · exact energy_asymmetry_of_top ht
  have hK : Model.finitePerimeter K := ⟨hm.1.1.measurableSet,body_perimeter_lt_top hm.1⟩
  have hp : Model.finitePerimeter E := ⟨he,perimeter_lt_top_of_energy_lt_top hf⟩
  have hμ := hE.trans_ne ENNReal.ofReal_ne_top
  have hi := integrableOn_id_of_potential hg hμ ((energy_lt_top_iff_integrableOn hp hμ hg).mp hf)
  exact (energy_asymmetry_iff_gap hg hm.1.1 hK hp (hE.trans hm.2.1.symm) hf).mpr
    (h E ⟨hv,hp,hE⟩ hi hfar)

theorem energy_quadratic_iff_local_gap
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K) :
    (∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ b : ℝ, 0 < b ∧ ∀ E, Model.adm v E → Bornology.IsBounded E →
      Model.asymmetry K E < ε → b * (Model.asymmetry K E)^2 ≤ Model.gap g K E := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨1,one_pos,c,hc,?_⟩
    intro E he hb _
    exact (measurable_energy_iff_first_moment_gap hn hv hg hm.1 hm.2.1).mp h E he
      ((continuous_id.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  · rintro ⟨ε,hε,b,hb,h⟩
    obtain ⟨c,hc,h'⟩ := gap_quadratic_away hn hv hg hm hε
    refine ⟨min b c,lt_min hb hc,(measurable_energy_iff_first_moment_gap hn hv hg hm.1 hm.2.1).mpr ?_⟩
    intro E he hi
    apply gap_profile_of_bounded hn hg.1 hm.1.1 hm.2.1 (f := fun a => min b c * a^2)
      (by fun_prop) _ he hi
    intro F hF hbd
    rcases lt_or_ge (Model.asymmetry K F) ε with hl | hr
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h F hF hbd hl)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (h' F hF ((continuous_id.continuousOn.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure) hr)

end Crossing.Contact
end
