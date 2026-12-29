module

public import Frontier.GaussStress
public import Frontier.Reciprocity

@[expose] public section

/-! Smooth extensions of scalar normal traces and uniform control of reciprocal fluxes. -/
open LiMath.Analysis
open scoped NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {N Z Y ξ : X → X} {f β γ : X → ℝ}
  {B C ε : ℝ}

theorem stressAction_contDiff (s : ℝ) (hY : ContDiff ℝ 2 Y)
    (hξ : ContDiff ℝ 1 ξ) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (stressAction Y ξ f s) := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hD : ContDiff ℝ 1 (fderiv ℝ Y) := hY.fderiv_right le_rfl
  exact (hD.clm_apply hξ).add (((hf.sub (T.contDiff.comp hD)).add contDiff_const).smul hξ)

/-- No convexity of the compact set or uniform derivative bounds over the family
of smooth approximants are needed here. -/
theorem smooth_normal_lift (s : ℝ) (hk : IsCompact K)
    (hN : ContDiff ℝ 2 N) (hγ : ContDiff ℝ 2 γ)
    (hξ : ContDiff ℝ 2 ξ) (hf : ContDiff ℝ 2 f) :
    let Y : X → X := fun x => γ x • N x
    ContDiff ℝ 2 Y ∧
      (∃ L : ℝ≥0, LipschitzOnWith L Y K) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ Y) K) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (stressAction Y ξ f s) K) := by
  intro Y
  have hY : ContDiff ℝ 2 Y := hγ.smul hN
  have hD : ContDiff ℝ 1 (fderiv ℝ Y) := hY.fderiv_right le_rfl
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hA := stressAction_contDiff s hY (hξ.of_le h12) (hf.of_le h12)
  exact ⟨hY, (hY.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk,
    hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk,
    hA.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk⟩

omit [FiniteDimensional ℝ X] in
/-- All scalar-shift terms drop out when comparing the two reciprocal fluxes. -/
theorem reciprocal_flux_difference (f : X → ℝ) (s : ℝ)
    (hZ : ∀ y ∈ skin K, Z y = β y • N y)
    (hY : ∀ y ∈ skin K, Y y = γ y • N y)
    (hN : ∀ y ∈ skin K, ‖N y‖ = 1)
    (hε : ∀ y ∈ skin K, |β y - γ y| ≤ ε)
    (hB : ∀ y ∈ skin K, ‖fderiv ℝ ξ y‖ ≤ B)
    (hC : ∀ y ∈ skin K, |traceDiv ξ y| ≤ C) :
    ∀ y ∈ skin K, |inner ℝ (N y) (reciprocalField Z ξ f s y) -
      inner ℝ (N y) (reciprocalField Y ξ f s y)| ≤ (B+C)*ε := by
  intro y hy
  have hd : ‖Z y - Y y‖ ≤ ε := by
    rw [hZ y hy, hY y hy, ← sub_smul, norm_smul, hN y hy, mul_one, Real.norm_eq_abs]
    exact hε y hy
  rw [← inner_sub_right, reciprocalField, reciprocalField, add_sub_add_right_eq_sub, ← map_sub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hN y hy, one_mul]
  change ‖fderiv ℝ ξ y (Z y - Y y) + (0 - traceDiv ξ y + 0) • (Z y - Y y)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [zero_sub, add_zero, norm_smul, norm_neg, Real.norm_eq_abs, add_mul]
  exact add_le_add
    (((fderiv ℝ ξ y).le_opNorm _).trans
      (mul_le_mul (hB y hy) hd (norm_nonneg _) ((norm_nonneg _).trans (hB y hy))))
    (mul_le_mul (hC y hy) hd (norm_nonneg _) ((abs_nonneg _).trans (hC y hy)))

end Crossing.Contact
end
