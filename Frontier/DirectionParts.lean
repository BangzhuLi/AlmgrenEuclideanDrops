module

public import Frontier.Model
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Directional integration by parts with a compactly supported test.
The composed field need not have growth or support bounds. -/
noncomputable section
namespace Crossing.Contact
open Set MeasureTheory

variable {n : ℕ} {E : Set (Model.X n)} {φ : Model.X n → ℝ}

private theorem scalar_directional_by_parts {g : Model.X n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ interior E)
    (hg : ContDiff ℝ 1 g) (v : Model.X n) :
    IntegrableOn (fun y => φ y * fderiv ℝ g y v) E ∧
    IntegrableOn (fun y => fderiv ℝ φ y v * g y) E ∧
    (∫ y in E, φ y * fderiv ℝ g y v) = - ∫ y in E, fderiv ℝ φ y v * g y := by
  have hφv : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgv : Continuous (fun y => fderiv ℝ g y v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun y => φ y * fderiv ℝ g y v) :=
    (hφ.continuous.mul hgv).integrable_of_hasCompactSupport hcs.mul_right
  have hj : Integrable (fun y => fderiv ℝ φ y v * g y) :=
    (hφv.mul hg.continuous).integrable_of_hasCompactSupport
      (hcs.fderiv_apply ℝ v).mul_right
  have hnot (y) (hy : y ∉ E) : y ∉ tsupport φ := fun h => hy (interior_subset (hsub h))
  refine ⟨hi.integrableOn, hj.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (hnot y hy), zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [fderiv_of_notMem_tsupport ℝ (hnot y hy), zero_apply, zero_mul])]
  -- Only φ * g must be globally Lipschitz. Use the constant 1 as the
  -- other function in the whole-space directional identity.
  have hfg : ContDiff ℝ 1 (φ * g) := hφ.mul hg
  have hs : HasCompactSupport (φ * g) := hcs.mul_right
  obtain ⟨_,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hfg one_ne_zero
  have hconst : LipschitzWith 0 (fun _ : Model.X n => (1 : ℝ)) := LipschitzWith.const _
  have h := hconst.integral_lineDeriv_mul_eq (μ := volume) hL hs (-v)
  have h₁ (y : Model.X n) : lineDeriv ℝ (fun _ : Model.X n => (1 : ℝ)) y (-v) = 0 := by
    rw [(differentiableAt_const (𝕜 := ℝ) (1 : ℝ)).lineDeriv_eq_fderiv]
    simp
  have h₂ (y) : lineDeriv ℝ (φ * g) y v =
      φ y * fderiv ℝ g y v + fderiv ℝ φ y v * g y := by
    rw [(hfg.differentiable one_ne_zero y).lineDeriv_eq_fderiv,
      fderiv_mul (hφ.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (g y)]
  apply eq_neg_of_add_eq_zero_left
  simpa only [h₁, zero_mul, integral_zero, neg_neg, h₂, mul_one, integral_add hi hj] using h.symm

/-- Transfer a directional derivative of T ∘ q onto the test function.
Both products are integrable on the whole space. -/
theorem comp_directional_by_parts {T q : Model.X n → Model.X n}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ interior E)
    (hT : ContDiff ℝ 1 T) (hq : ContDiff ℝ 1 q) (v w : Model.X n) :
    IntegrableOn (fun y => φ y * inner ℝ (fderiv ℝ T (q y) (fderiv ℝ q y v)) w) E ∧
    IntegrableOn (fun y => fderiv ℝ φ y v * inner ℝ (T (q y)) w) E ∧
    (∫ y in E, φ y * inner ℝ (fderiv ℝ T (q y) (fderiv ℝ q y v)) w) =
      - ∫ y in E, fderiv ℝ φ y v * inner ℝ (T (q y)) w := by
  let g := (innerSL ℝ w) ∘ (T ∘ q)
  have hg : ContDiff ℝ 1 g := (innerSL ℝ w).contDiff.comp (hT.comp hq)
  have he (y) : g y = inner ℝ (T (q y)) w := real_inner_comm (T (q y)) w
  have hd (y) : fderiv ℝ g y v = inner ℝ (fderiv ℝ T (q y) (fderiv ℝ q y v)) w := by
    have h := ((hT.differentiable one_ne_zero (q y)).hasFDerivAt).comp y
      (hq.differentiable one_ne_zero y).hasFDerivAt
    have hh := (innerSL ℝ w).hasFDerivAt.comp y h
    unfold g
    rw [hh.fderiv]
    exact real_inner_comm (fderiv ℝ T (q y) (fderiv ℝ q y v)) w
  simpa only [hd, he] using scalar_directional_by_parts hφ hcs hsub hg v

/-- The identity term with the same test and directions, ready to subtract. -/
theorem id_directional_by_parts
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ interior E)
    (v w : Model.X n) :
    IntegrableOn (fun y => φ y * inner ℝ v w) E ∧
    IntegrableOn (fun y => fderiv ℝ φ y v * inner ℝ y w) E ∧
    (∫ y in E, φ y * inner ℝ v w) = - ∫ y in E, fderiv ℝ φ y v * inner ℝ y w := by
  simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
    comp_directional_by_parts hφ hcs hsub contDiff_id contDiff_id v w

end Crossing.Contact
end
