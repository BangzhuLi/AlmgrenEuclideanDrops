import Frontier.BilateralLayer

/-! Domination is simultaneous for all finite boundary measures. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {t : Model.X n} {A B : ℝ}

theorem LayerCutoff.boundary_sq (P : LayerCutoff K t A B)
    (hn : 1 ≤ n) (hk : Model.body K) (hB : 0 ≤ B)
    (μ : Measure (Model.X n)) [IsFiniteMeasure μ] :
    (∫ y, (outerHeight K t y)^2 ∂μ) ≤ (∫ y, (min 1 |signedSupport K (y-t)|)^2 ∂μ) ∧
    (∫ y, (min 1 |signedSupport K (y-t)|)^2 ∂μ) ≤ (2*(4*B+1))^2 * (∫ y, P.τ y ^ 2 ∂μ) := by
  let d := fun y => min 1 |signedSupport K (y-t)|
  have hh : Continuous (fun y => signedSupport K (y-t)) :=
    (continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)
  have hd : Continuous d := continuous_const.min hh.abs
  have ho : Continuous (outerHeight K t) := continuous_const.min (continuous_const.max hh)
  have h₀ (y) : 0 ≤ outerHeight K t y := le_min zero_le_one (le_max_left _ _)
  have hle (y) : outerHeight K t y ≤ d y :=
    min_le_min le_rfl (max_le (abs_nonneg _) (le_abs_self _))
  have hd₀ (y) := (h₀ y).trans (hle y)
  have hi {f : Model.X n → ℝ} {b : ℝ} (h : Continuous f) (hb : ∀ y, |f y| ≤ b) :
      Integrable (fun y => f y ^ 2) μ := by
    refine (integrable_const (b^2)).mono' (h.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
  have h₁ := hi (b := 1) hd fun y => (abs_of_nonneg (hd₀ y)).le.trans (min_le_left _ _)
  have h₂ := hi (b := 1) ho fun y => (abs_of_nonneg (h₀ y)).le.trans (min_le_left _ _)
  refine ⟨integral_mono h₂ h₁ (fun y => pow_le_pow_left₀ (h₀ y) (hle y) 2),?_⟩
  rw [← integral_const_mul]
  refine integral_mono h₁ ((hi P.smooth.continuous P.bound).const_mul _) (fun y => ?_)
  have h := pow_le_pow_left₀ (hd₀ y) (P.bilateral hn hk hB y) 2
  rwa [mul_pow,sq_abs] at h

end Crossing.Contact
end
