module

public import Frontier.RadialIBP
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Scale derivative of a compactly weighted mollification. The variable
of differentiation is the radius, not the center. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


/-- Scalar component of the field averaged at a signed scale. -/
def radialPair (μ : Measure X) (b : X → ℝ) (V : X → X) (y e : X) (t : ℝ) :=
  ∫ z, inner ℝ (V (y + t • z)) e * b z ∂μ

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem radial_diff_bound (hV : LipschitzWith L V) (y e z : X) (s t : ℝ) :
    ‖inner ℝ (V (y + s • z)) e * b z - inner ℝ (V (y + t • z)) e * b z‖ ≤
      ((L : ℝ) * ‖z‖ * ‖e‖ * ‖b z‖) * ‖s-t‖ := by
  have hv := hV.dist_le_mul (y + s • z) (y + t • z)
  rw [dist_add_left,dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul] at hv
  rw [← sub_mul,← inner_sub_left,norm_mul]
  refine (mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg e))) (norm_nonneg _)).trans_eq ?_
  ring

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
private theorem radial_dom_integrable (hp : Continuous b) (hs : HasCompactSupport b)
    (e : X) (L : ℝ≥0) :
    Integrable (fun z => (L : ℝ) * ‖z‖ * ‖e‖ * ‖b z‖) μ := by
  have hc : Continuous (fun z : X => (L : ℝ) * ‖z‖ * ‖e‖) := by fun_prop
  exact (hc.mul hp.norm).integrable_of_hasCompactSupport hs.norm.mul_left

omit [FiniteDimensional ℝ X] in
theorem radial_pair_integral (hV : Continuous V) (hp : Continuous b) (hs : HasCompactSupport b)
    (y e : X) (t : ℝ) :
    Integrable (fun z => inner ℝ (V (y + t • z)) e * b z) μ :=
  (((hV.comp (continuous_const.add (continuous_id.const_smul t))).inner
    continuous_const).mul hp).integrable_of_hasCompactSupport hs.mul_left

omit [FiniteDimensional ℝ X] in
theorem radial_pair_continuous (hV : LipschitzWith L V)
    (hp : Continuous b) (hs : HasCompactSupport b) (y e : X) :
    Continuous (radialPair μ b V y e) := by
  let f := fun z => (L : ℝ) * ‖z‖ * ‖e‖ * ‖b z‖
  have hi : Integrable f μ := radial_dom_integrable hp hs e L
  refine (LipschitzWith.of_dist_le_mul (K := Real.nnabs (∫ z, f z ∂μ)) ?_).continuous
  intro s t
  simp only [radialPair,dist_eq_norm,Real.coe_nnabs]
  rw [← integral_sub (radial_pair_integral hV.continuous hp hs y e s)
    (radial_pair_integral hV.continuous hp hs y e t)]
  refine (norm_integral_le_of_norm_le (hi.mul_const ‖s-t‖)
    (Eventually.of_forall fun z => radial_diff_bound hV y e z s t)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- No second derivative of V is needed. The field need not be differentiable
at the center, and the derivative identity holds at every nonzero radius. -/
theorem radial_pair_derivative (hV : LipschitzWith L V)
    (hp : Continuous b) (hs : HasCompactSupport b) (y e : X) (ht : t ≠ 0) :
    Integrable (fun z => inner ℝ (fderiv ℝ V (y + t • z) z) e * b z) μ ∧
    HasDerivAt (radialPair μ b V y e)
      (∫ z, inner ℝ (fderiv ℝ V (y + t • z) z) e * b z ∂μ) t := by
  let F := fun (s : ℝ) (z : X) => inner ℝ (V (y + s • z)) e * b z
  let H := fun z : X => inner ℝ (fderiv ℝ V (y + t • z) z) e * b z
  let d := fun z => (L : ℝ) * ‖z‖ * ‖e‖ * ‖b z‖
  have hi (s : ℝ) : Integrable (F s) μ := radial_pair_integral hV.continuous hp hs y e s
  have hm : Measurable (fun z : X => fderiv ℝ V (y + t • z)) :=
    (measurable_fderiv ℝ V).comp (continuous_const.add (continuous_id.const_smul t)).measurable
  have hH : AEStronglyMeasurable H μ := by
    have hT : Continuous (fun a : (X →L[ℝ] X) × X => inner ℝ (a.1 a.2) e) :=
      (continuous_fst.clm_apply continuous_snd).inner continuous_const
    exact ((hT.measurable.comp (hm.prodMk measurable_id)).mul hp.measurable).aestronglyMeasurable
  have hl (z : X) : LipschitzWith (Real.nnabs (d z)) (fun s => F s z) := by
    apply LipschitzWith.of_dist_le_mul
    intro s r
    rw [dist_eq_norm,dist_eq_norm,Real.coe_nnabs,abs_of_nonneg (show 0 ≤ d z by unfold d; positivity)]
    exact radial_diff_bound hV y e z s r
  have hd : ∀ᵐ z ∂μ, HasDerivAt (fun s => F s z) (H z) t := by
    filter_upwards [ae_affine_smul (S := {x | DifferentiableAt ℝ V x})
      hV.ae_differentiableAt y ht] with z hz
    change DifferentiableAt ℝ V (y + t • z) at hz
    have h₀ : HasDerivAt (fun s : ℝ => y + s • z) z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add y
    have h₁ := hz.hasFDerivAt.comp_hasDerivAt t h₀
    have h₂ := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t h₁
    have h₃ : HasDerivAt (fun s : ℝ => inner ℝ e (V (y + s • z)))
        (inner ℝ e (fderiv ℝ V (y + t • z) z)) t := h₂
    simp_rw [real_inner_comm _ e] at h₃
    exact h₃.mul_const (b z)
  exact hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := H)
    (bound := d) (s := univ) univ_mem
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t) hH
    (Eventually.of_forall fun z => (hl z).lipschitzOnWith) (radial_dom_integrable hp hs e L) hd

end Crossing.Contact
end
