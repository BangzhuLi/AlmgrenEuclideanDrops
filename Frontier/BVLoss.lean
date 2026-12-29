module

public import Frontier.BVShiftTest
public import Frontier.BVSandwich

@[expose] public section

/-! The mass lost by translating a finite perimeter set is at most
perimeter times the translation length. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

theorem bv_loss (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (v : Model.X n) (hv : ‖v‖ ≤ 1) (a : ℝ) (ha : 0 < a) :
    volume.real (E \ ((fun x => x-a • v) ⁻¹' E)) ≤ a * (Model.perimeter E).toReal := by
  let A := E \ ((fun x => x-a • v) ⁻¹' E)
  have hm : MeasurableSet A := he.1.diff ((measurable_id.sub measurable_const) he.1)
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hE (measure_mono sdiff_subset)
  by_contra! H
  let ε := (volume.real A - a * (Model.perimeter E).toReal) / 3
  have hp : 0 < ε := div_pos (sub_pos.mpr H) (by norm_num)
  obtain ⟨K,U,φ,hK,hKA,hAU,hU,hUf,hKε,hUε,hφ,hs,hb,hk,hu⟩ :=
    indicator_smooth_sandwich hm hfin hp
  have haK : volume.real K ≤ ∫ x in E, φ x := by
    have h : K ⊆ E := hKA.trans sdiff_subset
    rw [← setIntegral_one_eq_measureReal]
    calc
      _ = ∫ x in K, φ x := setIntegral_congr_fun hK.measurableSet fun x hx => (hk x hx).symm
      _ ≤ _ := setIntegral_mono_set (hφ.continuous.integrable_of_hasCompactSupport hs).integrableOn
        (ae_of_all _ fun x => (hb x).1) (Eventually.of_forall h)
  let B := U \ A
  have hmB : MeasurableSet B := hU.measurableSet.diff hm
  have hbF : volume B ≠ ⊤ := ne_top_of_le_ne_top hUf (measure_mono sdiff_subset)
  have hbI : Integrable (B.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hmB).mpr (integrableOn_const hbF)
  let g := fun x => B.indicator (fun _ => (1:ℝ)) (x + a • v)
  have hi : Integrable g volume := (measurePreserving_add_right volume (a • v)).integrable_comp_of_integrable hbI
  have hbg : (∫ x in E, φ (x + a • v)) ≤ volume.real B := by
    have hc : Continuous (fun x => φ (x+a • v)) :=
      hφ.continuous.comp (continuous_id.add continuous_const)
    have hiφ : Integrable (fun x => φ (x+a • v)) volume := hc.integrable_of_hasCompactSupport (hs.comp_homeomorph (Homeomorph.addRight (a • v)))
    calc
      _ ≤ ∫ x in E, g x := setIntegral_mono_on hiφ.integrableOn hi.integrableOn he.1 <| by
        intro x hx
        have ht : x+a • v ∉ A := fun ht => ht.2 (show x+a • v - a • v ∈ E by simpa)
        by_cases hu' : x+a • v ∈ U
        · exact (hb _).2.trans_eq (indicator_of_mem (show x+a • v ∈ B from ⟨hu',ht⟩) (fun _ => (1:ℝ))).symm
        · rw [hu _ hu']
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      _ ≤ ∫ x, g x := setIntegral_le_integral hi (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = _ := by
        unfold g
        rw [integral_add_right_eq_self (B.indicator (fun _ => (1:ℝ))) (a • v),
          integral_indicator hmB, setIntegral_one_eq_measureReal]
  have hle := shifted_test_perimeter hE he hφ.neg hs.neg (fun x => by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hb x).1] using (hb x).2) v hv a ha
  simp only [integral_neg] at hle
  change volume.real B < ε at hUε
  unfold ε at hUε hKε
  change volume.real A > _ at H
  linarith

end Crossing.Contact
end
