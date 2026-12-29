module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory MeasureTheory.Measure
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- A full-measure set is still full under any nondegenerate affine rescaling.
It need not be supplied as a Borel set. -/
theorem ae_affine_smul {S : Set X} (hS : ∀ᵐ y ∂μ, y ∈ S) (x : X) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ z ∂μ, x + r • z ∈ S := by
  exact (quasiMeasurePreserving_smul μ hr).ae
    ((measurePreserving_add_left μ x).quasiMeasurePreserving.ae hS)

theorem ae_affine_sub_smul {S : Set X} (hS : ∀ᵐ y ∂μ, y ∈ S) (x : X) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ z ∂μ, x - r • z ∈ S := by
  simpa only [neg_smul, sub_eq_add_neg] using ae_affine_smul hS x (neg_ne_zero.mpr hr)

end Crossing.Contact
end
