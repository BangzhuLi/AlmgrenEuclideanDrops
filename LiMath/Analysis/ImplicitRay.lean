module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! A scalar implicit branch with a nonzero vertical derivative. -/
open Filter
open scoped Topology ContDiff

namespace LiMath.Analysis

private theorem invertible_scalar (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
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

/-- A nonzero vertical derivative yields a local twice continuously
differentiable branch through the prescribed root. -/
theorem implicit_ray {G : ℝ × ℝ → ℝ} {θ : ℝ} (hg : ContDiffAt ℝ 2 G (0,θ))
    (hzero : G (0,θ) = 0) (hvert : fderiv ℝ G (0,θ) (0,1) ≠ 0) :
    ∃ r : ℝ → ℝ, r 0 = θ ∧ ContDiffAt ℝ 2 r 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), G (t,r t) = 0 := by
  have hinv : (fderiv ℝ G (0,θ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    invertible_scalar _ hvert
  have pn : (2 : ℕ∞ω) ≠ 0 := by decide
  exact ⟨hg.implicitFunction pn hinv, hg.implicitFunction_apply_self pn hinv,
    hg.contDiffAt_implicitFunction pn hinv,
    (hg.eventually_apply_implicitFunction pn hinv).mono fun _ h => h.trans hzero⟩

/-- Equivalent input phrased using the ordinary derivative on the vertical line. -/
theorem implicit_ray_deriv {G : ℝ × ℝ → ℝ} {θ : ℝ} (hg : ContDiffAt ℝ 2 G (0,θ))
    (hzero : G (0,θ) = 0) (hvert : deriv (fun s => G (0,s)) θ ≠ 0) :
    ∃ r : ℝ → ℝ, r 0 = θ ∧ ContDiffAt ℝ 2 r 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), G (t,r t) = 0 := by
  have hs : HasFDerivAt (fun s => G (0,s))
      (fderiv ℝ G (0,θ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) θ :=
    (hg.hasStrictFDerivAt_fderiv (by decide)).hasFDerivAt.comp θ
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  rw [hs.hasDerivAt.deriv] at hvert
  exact implicit_ray hg hzero hvert

end LiMath.Analysis

