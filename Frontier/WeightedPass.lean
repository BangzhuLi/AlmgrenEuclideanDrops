module

public import Frontier.RootOverlap

@[expose] public section

/-! The weighted estimate of §9.2 from the compensated integral
and its pointwise error in paired coordinates. -/
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J a d F : Ω → ℝ} {δ C R B : ℝ}

theorem weighted_compensated_error (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hJ : Integrable J μ) (hj : ∀ᵐ x ∂μ, 0 ≤ J x) (hcost : (∫ x, J x ∂μ) ≤ B * δ)
    (ha : Integrable a μ) (hw : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hd : AEStronglyMeasurable d μ)
    (hf : Integrable F μ) (hh : |∫ x, F x ∂μ| ≤ C * δ)
    (he : ∀ᵐ x ∂μ, |a x * d x - F x| ≤ R * (Real.sqrt (J x) * Real.sqrt (a x) + J x)) :
    |∫ x, a x * d x ∂μ| ≤
      (C + R * (B + Real.sqrt B)) * (δ + Real.sqrt (δ * ∫ x, a x ∂μ)) := by
  obtain ⟨hi,hl⟩ := root_overlap hJ ha hj hw
  have hi' : Integrable (fun x => R * (Real.sqrt (J x) * Real.sqrt (a x) + J x)) μ :=
    (hi.add hJ).const_mul R
  let e := fun x => a x * d x - F x
  have hb : ∀ᵐ x ∂μ, ‖e x‖ ≤ R * (Real.sqrt (J x) * Real.sqrt (a x) + J x) := by
    simpa only [Real.norm_eq_abs,e] using he
  have he' : Integrable e μ := hi'.mono'
    ((ha.aestronglyMeasurable.mul hd).sub hf.aestronglyMeasurable) hb
  have hnorm := norm_integral_le_of_norm_le hi' hb
  rw [Real.norm_eq_abs,integral_const_mul,integral_add hi hJ] at hnorm
  have hopt : Real.sqrt ((∫ x, J x ∂μ) * ∫ x, a x ∂μ) ≤
      Real.sqrt B * Real.sqrt (δ * ∫ x, a x ∂μ) := by
    rw [← Real.sqrt_mul hB,← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcost (integral_nonneg_of_ae hw))
  have hi2 := hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add (hl.trans hopt) hcost) hR)
  have hab : (∫ x, a x * d x ∂μ) = (∫ x, e x ∂μ) + ∫ x, F x ∂μ := by
    rw [← integral_add he' hf]
    simp only [e,sub_add_cancel]
  rw [hab]
  refine (abs_add_le _ _).trans ((add_le_add hi2 hh).trans ?_)
  have ht := Real.sqrt_nonneg (δ * ∫ x, a x ∂μ)
  linarith only [mul_nonneg hC ht, mul_nonneg (mul_nonneg hR hB) ht,
    mul_nonneg (mul_nonneg hR (Real.sqrt_nonneg B)) hδ]

theorem weighted_test_of_compensated {n : ℕ} {K : Set (Model.X n)}
    {Y : Model.X n → Model.X n} {d J : Model.X n → ℝ}
    (hk : volume K ≠ ⊤) (hy : AEMeasurable Y (volume.restrict K))
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hJ : IntegrableOn J K volume) (hj : ∀ᵐ x ∂volume.restrict K, 0 ≤ J x)
    (hcost : (∫ x in K, J x) ≤ B * δ)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (he : ∀ a : Model.X n → ℝ, ContDiff ℝ ∞ a → (∀ z, a z ∈ Icc 0 1) →
      (∀ z, ‖gradient a z‖ ≤ 2 * Real.sqrt (a z)) →
      ∃ F : Model.X n → ℝ, IntegrableOn F K volume ∧ |∫ x in K, F x| ≤ C * δ ∧
        ∀ᵐ x ∂volume.restrict K, |a (Y x-x) * d x - F x| ≤
          R * (Real.sqrt (J x) * Real.sqrt (a (Y x-x)) + J x)) :
    WeightedDisplacementTest K Y d δ (C + R * (B + Real.sqrt B)) := by
  intro a ha hbd hg
  obtain ⟨F,hF,hb,hr⟩ := he a ha hbd hg
  have hi : IntegrableOn (fun x => a (Y x-x)) K volume := by
    refine (integrableOn_const (C := (1:ℝ)) hk).mono'
      (ha.continuous.measurable.comp_aemeasurable (hy.sub aemeasurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hbd _).1]
    exact (hbd _).2
  exact weighted_compensated_error hδ hC hR hB hJ hj hcost hi
    (Eventually.of_forall fun _ => (hbd _).1) hd hF hb hr

end Crossing.Contact
end
