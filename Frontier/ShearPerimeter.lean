module

public import Frontier.ShearMap

@[expose] public section

/-! The sum of the two Piola pullbacks is an admissible test after
normalization by 2 + t². No differentiability of the boundary is used. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

theorem shear_pair_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : inner ℝ u v = 0) (t : ℝ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(shearEquiv h t).symm x + (shearEquiv h (-t)).symm y‖ ≤ 2 + t^2 := by
  have he : (shearEquiv h t).symm x + (shearEquiv h (-t)).symm y =
      (x+y) + ((-t) * inner ℝ v (x-y)) • u := by
    change shearLin u v (-t) x + shearLin u v (- -t) y = _
    rw [shearLin_apply,shearLin_apply,inner_sub_right]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,abs_neg]
  have hc := abs_real_inner_le_norm v (x-y)
  rw [hv,one_mul] at hc
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (abs_nonneg t))).trans ?_
  nlinarith only [parallelogram_law_with_norm ℝ x y, sq_abs t,
    sq_nonneg (‖x+y‖-2),sq_nonneg (‖x-y‖-2*|t|),
    pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2]

theorem shear_pull_div (A : Model.X n ≃L[ℝ] Model.X n)
    {Z : Model.X n → Model.X n} (hz : ContDiff ℝ 1 Z) (x : Model.X n) :
    traceDiv (fun z => A.symm (Z (A z))) x = traceDiv Z (A x) := by
  have hZ := (hz.differentiable one_ne_zero (A x)).hasFDerivAt
  have hd := A.symm.hasFDerivAt.comp x (hZ.comp x A.hasFDerivAt)
  unfold traceDiv
  change LinearMap.trace ℝ _ (fderiv ℝ (A.symm ∘ Z ∘ A) x).toLinearMap = _
  rw [hd.fderiv]
  exact LinearMap.trace_conj' (fderiv ℝ Z (A x)).toLinearMap A.symm.toLinearEquiv

theorem test_sup_le_real {b : ℝ}
    (h : ∀ Z, Model.test Z (univ : Set (Model.X n)) → (∫ x in E, Model.divField Z x) ≤ b) :
    (Model.perimeter E).toReal ≤ b := by
  have h₀ : Model.test (fun _ : Model.X n => (0 : Model.X n)) univ :=
    ⟨contDiff_const,by simp [HasCompactSupport, tsupport],subset_univ _,by simp⟩
  have hb := h _ h₀
  simp [Model.divField] at hb
  apply ENNReal.toReal_le_of_le_ofReal hb
  exact iSup_le fun Z => iSup_le fun hz => ENNReal.ofReal_le_ofReal (h Z hz)

theorem pair_trace_test_le (hk : Model.body K)
    {Z W : Model.X n → Model.X n} (hz : ContDiff ℝ 1 Z) (hw : ContDiff ℝ 1 W)
    {c : ℝ} (hc : 0 < c) (hb : ∀ x, ‖Z x + W x‖ ≤ c) :
    (∫ x in K, traceDiv Z x) + (∫ x in K, traceDiv W x) ≤ c * (Model.perimeter K).toReal := by
  have hu : ContDiff ℝ 1 (c⁻¹ • (Z + W)) := (hz.add hw).const_smul (c⁻¹)
  have hn : ∀ x, ‖(c⁻¹ • (Z + W)) x‖ ≤ 1 := by
    intro x
    rw [Pi.smul_apply,Pi.add_apply,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hc,mul_one]
    exact hb x
  have h := integral_traceDiv_le_perimeter hk.1.isBounded
    ⟨hk.1.measurableSet,body_perimeter_lt_top hk⟩ hu hn
  have he : traceDiv (c⁻¹ • (Z + W)) =
      fun x => c⁻¹ * (traceDiv Z x + traceDiv W x) := by
    funext z
    unfold traceDiv
    have hadd : DifferentiableAt ℝ (Z+W) z := (hz.add hw).differentiable one_ne_zero z
    rw [fderiv_const_smul hadd,
      fderiv_add (hz.differentiable one_ne_zero z) (hw.differentiable one_ne_zero z),
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add, map_smul,
      map_add, smul_eq_mul]
  rw [he, integral_const_mul,integral_add (traceDiv_integrable_body hk hz)
    (traceDiv_integrable_body hk hw), inv_mul_le_iff₀ hc] at h
  exact h

theorem shear_pair_perimeter (hk : Model.body K) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : inner ℝ u v = 0) (t : ℝ) :
    (Model.perimeter (shearEquiv h t '' K)).toReal +
      (Model.perimeter (shearEquiv h (-t) '' K)).toReal ≤
      (2+t^2) * (Model.perimeter K).toReal := by
  rw [← le_sub_iff_add_le]
  apply test_sup_le_real
  intro Z hz
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply test_sup_le_real
  intro W hw
  rw [le_sub_iff_add_le']
  let A := shearEquiv h t
  let B := shearEquiv h (-t)
  have hf : ContDiff ℝ 1 (fun x => A.symm (Z (A x))) :=
    A.symm.contDiff.comp (hz.1.comp A.contDiff)
  have hg : ContDiff ℝ 1 (fun x => B.symm (W (B x))) :=
    B.symm.contDiff.comp (hw.1.comp B.contDiff)
  have hi := pair_trace_test_le hk hf hg (c := 2+t^2) (by positivity)
    (fun x => shear_pair_norm hu hv h t (hz.2.2.2 _) (hw.2.2.2 _))
  simp only [shear_pull_div _ hz.1,shear_pull_div _ hw.1] at hi
  rw [(shear_preserving hu h t).setIntegral_image_emb A.toHomeomorph.measurableEmbedding,
      (shear_preserving hu h (-t)).setIntegral_image_emb B.toHomeomorph.measurableEmbedding]
  simp only [divField_eq_traceDiv]
  exact hi

end Crossing.Contact
end
