module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! A scalar implicit branch is unique jointly near the base point,
including when the parameters vary in a Banach space. -/
open Filter
open scoped Topology ContDiff

namespace LiMath.Analysis

private theorem invertible_vertical (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (t : ℝ) : L t = t * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro t
    change L ((L 1)⁻¹ * t) = t
    rw [he, mul_comm, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  · apply ContinuousLinearMap.ext
    intro t
    change (L 1)⁻¹ * L t = t
    rw [he t, mul_comm t, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The last clause identifies every nearby zero, with no independent
choice of branch at different parameter points. -/
theorem implicit_scalar_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ∞ω} {F : E × ℝ → ℝ} {a : E} {b : ℝ}
    (hk : k ≠ 0) (hF : ContDiffAt ℝ k F (a,b))
    (hzero : F (a,b) = 0) (hvert : deriv (fun t => F (a,t)) b ≠ 0) :
    ∃ s : E → ℝ, s a = b ∧ ContDiffAt ℝ k s a ∧
      (∀ᶠ u in 𝓝 a, F (u,s u) = 0) ∧
      (∀ᶠ q in 𝓝 (a,b), F q = 0 ↔ s q.1 = q.2) := by
  have hline : HasDerivAt (fun t => (a,t)) (0, (1 : ℝ)) b :=
    ((hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b)).hasDerivAt
  have hd := (hF.hasStrictFDerivAt_fderiv hk).hasFDerivAt.comp_hasDerivAt b hline
  change deriv (F ∘ (fun t => (a,t))) b ≠ 0 at hvert
  rw [hd.deriv] at hvert
  have hi : (fderiv ℝ F (a,b) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    invertible_vertical _ hvert
  refine ⟨hF.implicitFunction hk hi, hF.implicitFunction_apply_self hk hi,
    hF.contDiffAt_implicitFunction hk hi,
    (hF.eventually_apply_implicitFunction hk hi).mono fun _ h => h.trans hzero, ?_⟩
  simpa only [hzero] using hF.eventually_apply_eq_iff_implicitFunction hk hi

end LiMath.Analysis
