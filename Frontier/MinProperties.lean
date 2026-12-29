module

public import Frontier.ConvexExistence

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

/-- The nonnegative shifted integral in the energy controls the perimeter.
The potential need not be regular for this implication. -/
theorem perimeter_lt_top_of_energy_lt_top (h : Model.energy g K < ⊤) :
    Model.perimeter K < ⊤ := by
  let c := sInf (Set.range g)
  have hl : (Model.perimeter K : EReal) + ((c * (volume K).toReal : ℝ) : EReal) ≤
      Model.energy g K := by
    unfold Model.energy
    exact add_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)) le_rfl
  have hh := hl.trans_lt h
  by_contra! ht
  rw [top_unique ht, EReal.coe_ennreal_top, EReal.top_add_coe] at hh
  exact lt_irrefl _ hh

/-- Applies to every minimizer in the convex class, including minimizers
other than the one selected by the direct method. -/
theorem convex_min_properties (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hK : Model.convexMin g v K) :
    Model.adm v K ∧ IntegrableOn g K ∧ Model.energy g K < ⊤ ∧
    Model.energy g K = (((Model.perimeter K).toReal + ∫ x in K, g x : ℝ) : EReal) := by
  obtain ⟨B,hB,hvB,_,C,hC⟩ := exists_convex_competitor hn hv hg
  have he := (hK.2.2 B hB hvB).trans_lt (hC.trans_lt (EReal.coe_lt_top C))
  have hf : Model.finitePerimeter K :=
    ⟨hK.1.1.measurableSet, perimeter_lt_top_of_energy_lt_top he⟩
  exact ⟨⟨hv,hf,hK.2.1⟩,
    (energy_lt_top_iff_integrableOn hf hK.1.1.measure_lt_top.ne hg).mp he, he,
    energy_eq_real_bounded hf hK.1.1.isBounded hg⟩

end Crossing.Contact
end
