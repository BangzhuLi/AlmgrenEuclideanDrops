import Frontier.BVOverlap

/-! Smooth approximation of the lost part of a local translate.
Neither the phase nor its complement needs to have finite mass. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {J : Set (Model.X n)} {x : Model.X n} {r a H : ℝ}

theorem local_loss_of_tests (hj : MeasurableSet J) (v : Model.X n)
    (ht : ∀ φ : Model.X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ y, φ y ∈ Icc (0:ℝ) 1) → (∀ y ∉ ball x r, φ y = 0) →
      (∫ y in J, φ y) - (∫ y in J, φ (y + a • v)) ≤ H) :
    volume.real ((J ∩ ball x r) \ ((fun y => y-a • v) ⁻¹' J)) ≤ H := by
  let A := (J ∩ ball x r) \ ((fun y => y-a • v) ⁻¹' J)
  have hm : MeasurableSet A :=
    (hj.inter measurableSet_ball).diff ((measurable_id.sub measurable_const) hj)
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top
    (measure_mono (sdiff_subset.trans inter_subset_right))
  by_contra! hbad
  let ε := (volume.real A - H) / 3
  have hp : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨K,U,_,hK,hKA,hAU,hU,hUf,hKε,hUε,_⟩ := indicator_smooth_sandwich hm hfin hp
  obtain ⟨φ,hφ,hb',hs',ht'⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (hU.inter (isOpen_ball (x := x) (ε := r))) hK.isClosed
    (subset_inter (hKA.trans hAU) (hKA.trans (sdiff_subset.trans inter_subset_right)))
  have hs : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rw [hs']
    exact (isBounded_ball.subset inter_subset_right).isCompact_closure
  have hz (y) (hy : y ∉ ball x r) : φ y = 0 := by
    by_contra h
    have ht : y ∈ Function.support φ := h
    rw [hs'] at ht
    exact hy ht.2
  have hu (y) (hy : y ∉ U) : φ y = 0 := by
    by_contra h
    have ht : y ∈ Function.support φ := h
    rw [hs'] at ht
    exact hy ht.1
  have hk y (hy : y ∈ K) := (ht' y).mp hy
  have hb (y) : φ y ∈ Icc (0:ℝ) 1 := hb' ⟨y,rfl⟩
  have haK : volume.real K ≤ ∫ x in J, φ x := by
    have h : K ⊆ J := hKA.trans (sdiff_subset.trans inter_subset_left)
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
  have hbg : (∫ x in J, φ (x + a • v)) ≤ volume.real B := by
    have hc : Continuous (fun x => φ (x+a • v)) :=
      hφ.continuous.comp (continuous_id.add continuous_const)
    have hiφ : Integrable (fun x => φ (x+a • v)) volume := hc.integrable_of_hasCompactSupport (hs.comp_homeomorph (Homeomorph.addRight (a • v)))
    calc
      _ ≤ ∫ x in J, g x := setIntegral_mono_on hiφ.integrableOn hi.integrableOn hj <| by
        intro x hx
        have ht : x+a • v ∉ A := fun ht => ht.2 (show x+a • v - a • v ∈ J by simpa)
        by_cases hu' : x+a • v ∈ U
        · exact (hb _).2.trans_eq (indicator_of_mem (show x+a • v ∈ B from ⟨hu',ht⟩) (fun _ => (1:ℝ))).symm
        · rw [hu _ hu']
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      _ ≤ ∫ x, g x := setIntegral_le_integral hi (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = _ := by
        unfold g
        rw [integral_add_right_eq_self (B.indicator (fun _ => (1:ℝ))) (a • v),
          integral_indicator hmB, setIntegral_one_eq_measureReal]
  have hle := ht φ hφ hs hb hz
  change volume.real B < ε at hUε
  unfold ε at hUε hKε
  change volume.real A > _ at hbad
  linarith

end Crossing.Contact
end
