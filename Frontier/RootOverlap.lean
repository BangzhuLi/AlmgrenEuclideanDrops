module

public import Frontier.CollarFamily

@[expose] public section

/-! No lower bound on the mass of the test or on the defect. -/
open MeasureTheory Filter
noncomputable section
namespace Crossing.Contact
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J a : Ω → ℝ}

theorem root_overlap (hJ : Integrable J μ) (ha : Integrable a μ)
    (hj : ∀ᵐ x ∂μ, 0 ≤ J x) (hw : ∀ᵐ x ∂μ, 0 ≤ a x) :
    Integrable (fun x => Real.sqrt (J x) * Real.sqrt (a x)) μ ∧
    (∫ x, Real.sqrt (J x) * Real.sqrt (a x) ∂μ) ≤
      Real.sqrt ((∫ x, J x ∂μ) * ∫ x, a x ∂μ) := by
  let F := fun x => Real.sqrt (J x) * Real.sqrt (a x)
  have hi : Integrable F μ := by
    refine (hJ.add ha).mono' ?_ ?_
    · exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hJ.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable))
    filter_upwards [hj,hw] with x hx hy
    change ‖Real.sqrt (J x) * Real.sqrt (a x)‖ ≤ J x + a x
    rw [Real.norm_of_nonneg (by positivity)]
    have h := sq_nonneg (Real.sqrt (J x) - Real.sqrt (a x))
    rw [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy] at h
    linarith
  refine ⟨hi,?_⟩
  let c := Real.sqrt (∫ x, J x ∂μ)
  let s := Real.sqrt (∫ x, a x ∂μ)
  have h1 := integral_nonneg_of_ae hj
  have h2 := integral_nonneg_of_ae hw
  rw [Real.sqrt_mul h1]
  rcases h1.eq_or_lt with h|h
  · have he := (integral_eq_zero_iff_of_nonneg_ae hj hJ).mp h.symm
    rw [integral_eq_zero_of_ae]
    · positivity
    · filter_upwards [he] with x hx
      simp [show J x = 0 from hx]
  rcases h2.eq_or_lt with k|k
  · have he := (integral_eq_zero_iff_of_nonneg_ae hw ha).mp k.symm
    rw [integral_eq_zero_of_ae]
    · positivity
    · filter_upwards [he] with x hx
      simp [show a x = 0 from hx]
  have hp : 0 < 2*s*c := by unfold s c; positivity
  have hle : ∀ᵐ x ∂μ, (2*s*c)*F x ≤ s^2 * J x + c^2 * a x := by
    filter_upwards [hj,hw] with x hx hy
    have hg := sq_nonneg (s * Real.sqrt (J x) - c * Real.sqrt (a x))
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at hg
    unfold F
    linarith only [hg]
  have hh := integral_mono_ae (hi.const_mul (2*s*c))
    ((hJ.const_mul (s^2)).add (ha.const_mul (c^2))) hle
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (hJ.const_mul _) (ha.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  change (∫ x, F x ∂μ) ≤ c*s
  apply le_of_mul_le_mul_left _ hp
  rw [← show c^2 = ∫ x, J x ∂μ from Real.sq_sqrt h1,
    ← show s^2 = ∫ x, a x ∂μ from Real.sq_sqrt h2] at hh
  linarith only [hh]

end Crossing.Contact
end
