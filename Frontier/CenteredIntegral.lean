import Frontier.CenteredSplit

/-! The overlap contributes at most another copy of the unmatched cost.
All vector integrals use unnormalized volume. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

theorem norm_cost_le_double_remainder {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {μ ν : Measure X} {Z : X → Y} {a : Y}
    (hi : Integrable Z (μ + ν)) (hz : (∫ z, Z z ∂(μ+ν)) = 0)
    (hc : ∀ᵐ z ∂μ, Z z = a) :
    (∫ z, ‖Z z‖ ∂(μ+ν)) ≤ 2 * ∫ z, ‖Z z‖ ∂ν := by
  obtain ⟨hμ,hν⟩ := integrable_add_measure.mp hi
  have hc' : ∀ᵐ z ∂μ, ‖Z z‖ = ‖a‖ := hc.mono (fun _ h => congrArg norm h)
  have he : (∫ z, ‖Z z‖ ∂μ) = ‖∫ z, Z z ∂μ‖ := by
    rw [integral_congr_ae hc',integral_congr_ae hc,integral_const,integral_const,
      norm_smul_of_nonneg measureReal_nonneg,smul_eq_mul]
  rw [integral_add_measure hμ hν] at hz
  rw [integral_add_measure hμ.norm hν.norm,he,eq_neg_of_add_eq_zero_left hz,norm_neg,two_mul]
  exact add_le_add_left (norm_integral_le_integral_norm _) _

variable {n : ℕ} {K E : Set (Model.X n)} {π : Measure (Model.X n × Model.X n)}

theorem volume_center_integral (he : IntegrableOn id E)
    (hp : 0 < volume E) (hf : volume E < ∞) :
    (∫ y in E, y - Model.center E) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hf.ne
  have hi : Integrable (fun x => x) (volume.restrict E) := he
  have hv := ENNReal.toReal_pos hp.ne' hf.ne
  rw [integral_sub hi (integrable_const _), setIntegral_const, Model.center, smul_smul,
    Measure.real,mul_inv_cancel₀ hv.ne',one_smul,sub_self]

theorem coupling_centered_moment (hk : Model.body K) (hc : Model.center K = 0)
    (hv : volume E = volume K) (hi : IntegrableOn id E) (hπ : Model.coupling K E π) :
    Integrable (fun z => z.2 - Model.center E - z.1) π ∧
      (∫ z, z.2 - Model.center E - z.1 ∂π) = 0 := by
  have hp : 0 < volume K :=
    (isOpen_interior.measure_pos volume hk.2.2).trans_le (measure_mono interior_subset)
  have hk' : IntegrableOn id K := continuous_id.continuousOn.integrableOn_compact hk.1
  have hf : volume E < ∞ := hv.trans_lt hk.1.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hf.ne
  have hz : (∫ x in K, x) = 0 := by
    have h := volume_center_integral hk' hp hk.1.measure_lt_top
    simpa only [hc,sub_zero] using h
  have he : (∫ y in E, y - Model.center E) = 0 :=
    volume_center_integral hi (hp.trans_eq hv.symm) hf
  have hm : Integrable id (π.map Prod.fst) := by rw [hπ.2.1]; exact hk'
  have hn : Integrable (fun y => y - Model.center E) (π.map Prod.snd) := by
    rw [hπ.2.2]
    exact (show Integrable (fun x => x) (volume.restrict E) from hi).sub (integrable_const _)
  have h₁ : Integrable Prod.fst π := hm.comp_measurable measurable_fst
  have h₂ : Integrable (fun z => z.2 - Model.center E) π := hn.comp_measurable measurable_snd
  refine ⟨h₂.sub h₁,?_⟩
  have hm' : (∫ z, z.1 ∂π) = 0 := by
    change (∫ z, id z.1 ∂π) = _
    rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,hπ.2.1]
    exact hz
  have hn' : (∫ z, z.2 - Model.center E ∂π) = 0 := by
    rw [← integral_map measurable_snd.aemeasurable hn.aestronglyMeasurable,hπ.2.2]
    exact he
  rw [integral_sub h₂ h₁,hm',hn',sub_zero]

end Crossing.Contact
end
