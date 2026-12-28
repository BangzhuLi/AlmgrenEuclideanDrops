import Frontier.Model
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! A finite unit polar has exactly the prescribed variation.
With the exterior normal convention the distributional gradient
of the indicator has a negative sign. The statements below use
only the measure and the unit polar. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    {N : Model.X n → Model.X n}

theorem polar_negative_integrable (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) :
    Integrable (fun x => -N x) μ := by
  have hi : Integrable N μ := Integrable.of_bound hN.aestronglyMeasurable 1
    (hu.mono fun _ h => h.le)
  exact hi.neg

theorem polar_variation (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) :
    (μ.withDensityᵥ (fun x => -N x)).variation = μ := by
  rw [Measure.variation_withDensityᵥ (polar_negative_integrable hN hu)]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [hu] with x hx
  change ‖-N x‖ₑ = 1
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.one_ne_top).mp
  rw [toReal_enorm,norm_neg,hx,ENNReal.toReal_one]

theorem polar_apply (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1)
    {S : Set (Model.X n)} (hs : MeasurableSet S) :
    μ.withDensityᵥ (fun x => -N x) S = -(∫ x in S, N x ∂μ) := by
  rw [withDensityᵥ_apply (polar_negative_integrable hN hu) hs,integral_neg]

end Crossing.Contact
end
