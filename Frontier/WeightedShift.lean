module

public import Frontier.BVShiftTest

@[expose] public section

/-! Distributions with zero horizontal derivative, tested along translated segments. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)}
  {μ : Measure (Model.X n × Model.X n)} [IsFiniteMeasure μ]
  {a f g : Model.X n → ℝ}

/-- Horizontal distributional derivative of a weighted marginal vanishes on Ω. -/
def HorizontalConstant (μ : Measure (Model.X n × Model.X n))
    (a : Model.X n → ℝ) (Ω : Set (Model.X n)) : Prop :=
  ∀ φ : Model.X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Model.X n, (∫ p, a p.2 * fderiv ℝ φ p.1 v ∂μ) = 0

theorem weighted_shift_derivative (ha : Continuous a) (hs : HasCompactSupport a)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Model.X n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ p, a p.2 * f (p.1+s • v) ∂μ)
      (∫ p, a p.2 * fderiv ℝ f (p.1+t • v) v ∂μ) t := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous ha
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨R,hR⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  let F := fun (s : ℝ) (p : Model.X n × Model.X n) => a p.2 * f (p.1+s • v)
  let D := fun (s : ℝ) (p : Model.X n × Model.X n) =>
    a p.2 * fderiv ℝ f (p.1+s • v) v
  have hF (s : ℝ) : Continuous (F s) :=
    (ha.comp continuous_snd).mul (hf.continuous.comp (continuous_fst.add continuous_const))
  have hi : Integrable (F t) μ := by
    refine (integrable_const (M*C)).mono' (hF t).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    unfold F
    rw [norm_mul]
    exact mul_le_mul (hM _) (hC _) (norm_nonneg _) hM0
  have hD : Continuous (D t) := (ha.comp continuous_snd).mul
    ((hd.comp (continuous_fst.add continuous_const)).clm_apply continuous_const)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := t) (bound := fun _ => M * (R * ‖v‖)) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hi hD.aestronglyMeasurable
    (ae_of_all _ fun p s _ => ?_) (integrable_const _) (ae_of_all _ fun p s _ => ?_)).2
  · unfold D
    rw [norm_mul]
    exact mul_le_mul (hM _) (((fderiv ℝ f _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hR _) (norm_nonneg v))) (norm_nonneg _) hM0
  · have hv : HasDerivAt (fun u : ℝ => p.1+u • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add p.1
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hv).const_mul _

/-- Translate the overlap of two test supports through the convex open set. -/
theorem HorizontalConstant.overlap (hz : HorizontalConstant μ a Ω)
    (ha : Continuous a) (hs : HasCompactSupport a) (hΩ : Convex ℝ Ω)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hfo : tsupport f ⊆ Ω)
    (hg : ContDiff ℝ 1 g) (hgo : tsupport g ⊆ Ω) (v : Model.X n) :
    (∫ p, a p.2 * (f (p.1 + v) * g p.1) ∂μ) =
      ∫ p, a p.2 * (f p.1 * g (p.1 + -v)) ∂μ := by
  let w := fun x => f x * g (x + -v)
  have hw : ContDiff ℝ 1 w := hf.mul (hg.comp (contDiff_id.add contDiff_const))
  have hcw : HasCompactSupport w := hc.mul_right (f' := fun x => g (x + -v))
  let q := fun t : ℝ => ∫ p, a p.2 * w (p.1+t • v) ∂μ
  have hdiff (t : ℝ) : HasDerivAt q
      (∫ p, a p.2 * fderiv ℝ w (p.1+t • v) v ∂μ) t :=
    weighted_shift_derivative ha hs hw hcw v t
  have hcq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hdiff t).continuousAt
  have hzero (t : ℝ) (ht : t ∈ Ico 0 1) : HasDerivAt q 0 t := by
    have hsub : tsupport (fun x => w (x+t • v)) ⊆ Ω := by
      intro x hx
      have hy : x+t • v ∈ tsupport w :=
        tsupport_comp_subset_preimage w (continuous_id.add continuous_const) hx
      have h₁ : x+t • v ∈ Ω := hfo (tsupport_mul_subset_left
        (g := fun x => g (x + -v)) hy)
      have h₂ : x+t • v + -v ∈ Ω := hgo
        (tsupport_comp_subset_preimage g (continuous_id.add continuous_const)
          (tsupport_mul_subset_right (f := f) hy))
      have h := hΩ.add_smul_sub_mem h₁ h₂ ⟨ht.1,ht.2.le⟩
      simpa only [add_sub_cancel_left,smul_neg,add_neg_cancel_right] using h
    have h := hz _ (hw.comp (contDiff_id.add contDiff_const))
      (hcw.comp_homeomorph (Homeomorph.addRight (t • v))) hsub v
    change (∫ p, a p.2 * fderiv ℝ (fun x => w (x+t • v)) p.1 v ∂μ) = 0 at h
    simp only [fderiv_comp_add_right] at h
    exact h ▸ hdiff t
  have hb := norm_image_sub_le_of_norm_deriv_right_le_segment (C := 0) (a := 0) (b := 1)
    hcq.continuousOn (fun t ht => (hzero t ht).hasDerivWithinAt)
    (fun _ _ => le_of_eq norm_zero) 1 (right_mem_Icc.mpr zero_le_one)
  have he : q 1 = q 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))
  simpa only [q,w,one_smul,zero_smul,add_zero,add_neg_cancel_right] using he

end Crossing.Contact
end
