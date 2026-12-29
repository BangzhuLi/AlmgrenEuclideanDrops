module

public import Frontier.RadialScale

@[expose] public section

/-! Quantitative radial mean property for curl-free Lipschitz fields.
Only an almost-everywhere trace error on one open ball enters. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


private theorem radial_segment {F D : ℝ → ℝ} {C : ℝ}
    (ht : 0 < t) (hF : Continuous F)
    (hD : ∀ r ∈ Ioc 0 t, HasDerivAt F (D r) r)
    (hC : ∀ r ∈ Ioc 0 t, ‖D r‖ ≤ C) :
    |F t - F 0| ≤ C * t := by
  let G := fun s => F (t-s)
  have hg : Continuous G := hF.comp (continuous_const.sub continuous_id)
  have h (s) (hs : s ∈ Ico 0 t) : t-s ∈ Ioc 0 t :=
    ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1⟩
  have hd (s) (hs : s ∈ Ico 0 t) : HasDerivWithinAt G (-(D (t-s))) (Ici s) s := by
    have hx : HasDerivAt (fun r => t-r) (-1) s := (hasDerivAt_id' s).const_sub t
    have hu := (hD _ (h s hs)).comp s hx
    rw [mul_neg_one] at hu
    exact hu.hasDerivWithinAt
  have he := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := t)
    (f := G) (f' := fun s => -(D (t-s))) hg.continuousOn hd
    (fun s hs => (norm_neg _).le.trans (hC _ (h s hs))) t (right_mem_Icc.mpr ht.le)
  simpa only [G,sub_self,sub_zero,Real.norm_eq_abs,abs_sub_comm (F 0)] using he

theorem RadialUnit.trace_moment (hb : RadialUnit μ b) (V : X → X)
    {c M : ℝ} (hM : 0 ≤ M) (y e : X)
    (hh : ∀ᵐ z ∂μ, b z ≠ 0 → |traceDiv V (y + t • z) - c| ≤ M) :
    ‖∫ z, traceDiv V (y + t • z) * (b z * inner ℝ z e) ∂μ‖ ≤ M * ‖e‖ := by
  let F := fun z => (traceDiv V (y + t • z) - c) * (b z * inner ℝ z e)
  have hi := hb.smooth.continuous.integrable_of_hasCompactSupport (μ := μ) hb.compact
  have ht : Measurable (traceDiv V) := by
    let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
    exact tr.continuous.measurable.comp (measurable_fderiv ℝ V)
  have hm : AEStronglyMeasurable F μ :=
    ((((ht.comp (continuous_const.add (continuous_id.const_smul t)).measurable).sub
      measurable_const).mul (hb.smooth.continuous.mul
      (continuous_id.inner continuous_const)).measurable)).aestronglyMeasurable
  have hl : ∀ᵐ z ∂μ, ‖F z‖ ≤ b z * (M * ‖e‖) := by
    filter_upwards [hh] with z hz
    by_cases h : b z = 0
    · simp [F,h]
    have hz' := (mem_ball_zero_iff.mp (hb.support h)).le
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hb.nonneg _),mul_left_comm _ (b z)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hz h)
      ((abs_real_inner_le_norm z e).trans (mul_le_of_le_one_left (norm_nonneg _) hz'))
      (abs_nonneg _) hM) (hb.nonneg _)
  have h₁ := (hi.mul_const (M * ‖e‖)).mono' hm hl
  have h₂ : Integrable (fun z => c * (b z * inner ℝ z e)) μ :=
    ((hb.smooth.continuous.mul (continuous_id.inner continuous_const)).integrable_of_hasCompactSupport
      hb.compact.mul_right).const_mul c
  have he : (fun z => traceDiv V (y + t • z) * (b z * inner ℝ z e)) =
      fun z => F z + c * (b z * inner ℝ z e) := by
    ext z
    unfold F
    ring
  rw [he,integral_add h₁ h₂,integral_const_mul,hb.centered,mul_zero,add_zero]
  exact (norm_integral_le_of_norm_le (hi.mul_const _) hl).trans_eq
    (by rw [integral_mul_const,hb.mass,one_mul])

theorem radial_pair_error (hV : LipschitzWith L V) (hb : RadialUnit μ b)
    {c M : ℝ} (hM : 0 ≤ M) (y e : X) (ht : 0 < t)
    (he : ∀ᵐ x ∂μ, x ∈ ball y t →
      (fderiv ℝ V x).toLinearMap.IsSymmetric ∧ |traceDiv V x - c| ≤ M) :
    |radialPair μ b V y e t - inner ℝ (V y) e| ≤ M * ‖e‖ * t := by
  have hz : radialPair μ b V y e 0 = inner ℝ (V y) e := by
    simp only [radialPair,zero_smul,add_zero,integral_const_mul,hb.mass,mul_one]
  let D := fun r : ℝ => ∫ z, traceDiv V (y + r • z) * (b z * inner ℝ z e) ∂μ
  have loc (r) (hr : r ∈ Ioc 0 t) : ∀ᵐ z ∂μ, b z ≠ 0 →
      (fderiv ℝ V (y + r • z)).toLinearMap.IsSymmetric ∧
      |traceDiv V (y + r • z) - c| ≤ M := by
    filter_upwards [ae_affine_smul (S := {x | x ∈ ball y t →
      (fderiv ℝ V x).toLinearMap.IsSymmetric ∧ |traceDiv V x - c| ≤ M})
      he y hr.1.ne'] with z h
    intro hne
    apply h
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1.le]
    exact (mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.mp (hb.support hne))).trans_le hr.2
  rw [← hz]
  refine radial_segment (D := D) ht
    (radial_pair_continuous hV hb.smooth.continuous hb.compact y e) ?_ ?_
  · intro r hr
    exact radial_scale_identity hV (hb.smooth.of_le (by simp)) hb.compact hb.radial y e hr.1.ne'
      ((loc r hr).mono fun _ hz hn => (hz hn).1)
  intro r hr
  exact hb.trace_moment V hM y e ((loc r hr).mono fun _ hz hn => (hz hn).2)

end Crossing.Contact
end
