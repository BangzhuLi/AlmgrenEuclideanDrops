module

public import LiMath.Analysis.StressDiv
public import Frontier.BoundaryAtlas

@[expose] public section

/-! Reciprocal stress flux: only the test field needs a second derivative. -/
open Filter LiMath.Analysis
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {Z ξ : X → X} {f : X → ℝ} {x : X}

/-- Flux built from the derivative of the test field. -/
def reciprocalField (Z ξ : X → X) (f : X → ℝ) (a : ℝ) (x : X) :=
  stressTensor ξ (fun _ => 0) 0 x (Z x) + (f x + a) • ξ x

theorem traceDiv_reciprocal (a : ℝ)
    (hξ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ξ y)
    (hξξ : DifferentiableAt ℝ (fderiv ℝ ξ) x)
    (hZ : DifferentiableAt ℝ Z x) (hf : DifferentiableAt ℝ f x) :
    traceDiv (reciprocalField Z ξ f a) x =
      LinearMap.trace ℝ X (stressTensor Z f a x * (fderiv ℝ ξ x).toLinearMap) +
      inner ℝ (gradient f x) (ξ x) := by
  have h0 : DifferentiableAt ℝ (fun _ : X => (0 : ℝ)) x := differentiableAt_const _
  have h := traceDiv_stress 0 hξ hξξ hZ h0
  rw [inner_gradient_left, (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).fderiv,
    zero_apply, add_zero] at h
  have ht := hasFDerivAt_stress 0 hξξ hZ h0
  have hu := (hf.hasFDerivAt.add_const a).fun_smul hξ.self_of_nhds.hasFDerivAt
  rw [inner_gradient_left, traceDiv, show reciprocalField Z ξ f a =
      (fun y => stressTensor ξ (fun _ => 0) 0 y (Z y) + (f y + a) • ξ y) from rfl,
      (ht.fun_add hu).fderiv]
  rw [traceDiv, ht.fderiv] at h
  rw [ContinuousLinearMap.toLinearMap_add, map_add, h]
  change _ + LinearMap.trace ℝ X
    ((f x + a) • (fderiv ℝ ξ x).toLinearMap + (fderiv ℝ f x).toLinearMap.smulRight (ξ x)) = _
  simp only [stressTensor, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
    LinearMap.trace_smulRight, smul_eq_mul, traceDiv]
  rw [LinearMap.trace_mul_comm ℝ (fderiv ℝ ξ x).toLinearMap]
  rw [show (fderiv ℝ f x).toLinearMap (ξ x) = fderiv ℝ f x (ξ x) from rfl]
  ring

theorem traceDiv_reciprocal_eq_stress (a : ℝ)
    (hξ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ξ y)
    (hξξ : DifferentiableAt ℝ (fderiv ℝ ξ) x)
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hZZ : DifferentiableAt ℝ (fderiv ℝ Z) x)
    (hf : DifferentiableAt ℝ f x) :
    traceDiv (reciprocalField Z ξ f a) x =
      traceDiv (fun y => stressTensor Z f a y (ξ y)) x := by
  rw [traceDiv_reciprocal a hξ hξξ hZ.self_of_nhds hf,
    traceDiv_stress a hZ hZZ hξ.self_of_nhds hf]

/-- No second derivative hypothesis or convexity is needed for the flux bound.
Only the four input maps entering its pointwise formula must be Lipschitz. -/
theorem reciprocalField_lipschitzOnWith (a : ℝ) {K : Set X} {c₁ c₂ c₃ c₄ : ℝ≥0}
    (hk : IsCompact K) (hZ : LipschitzOnWith c₁ Z K) (hξ : LipschitzOnWith c₂ ξ K)
    (hf : LipschitzOnWith c₃ f K) (hD : LipschitzOnWith c₄ (fderiv ℝ ξ) K) :
    ∃ c : ℝ≥0, LipschitzOnWith c (reciprocalField Z ξ f a) K := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  let Φ : (X →L[ℝ] X) × X × X × ℝ → X := fun p =>
    p.1 p.2.1 + (0 - T p.1 + 0) • p.2.1 + (p.2.2.2 + a) • p.2.2.1
  have hΦ : ContDiff ℝ 1 Φ := by
    unfold Φ
    have h₁ : ContDiff ℝ 1 (fun p : (X →L[ℝ] X) × X × X × ℝ => p.1) := contDiff_fst
    have h₂ : ContDiff ℝ 1 (fun p : (X →L[ℝ] X) × X × X × ℝ => p.2) := contDiff_snd
    exact ((h₁.clm_apply h₂.fst).add
      (((contDiff_const.sub (T.contDiff.comp h₁)).add contDiff_const).smul h₂.fst)).add
        ((h₂.snd.snd.add contDiff_const).smul h₂.snd.fst)
  have hp := hD.prodMk (hZ.prodMk (hξ.prodMk hf))
  obtain ⟨c,hc⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hk.image_of_continuousOn hp.continuousOn) hΦ.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, hc.comp hp (Set.mapsTo_image _ _)⟩

end Crossing.Contact
end
