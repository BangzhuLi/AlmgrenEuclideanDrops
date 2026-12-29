module

public import Frontier.WeakInverse

@[expose] public section

/-! Bounds, integrability and one-sided support containment on a fixed target. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {r d : ℝ} {D : Model.X n → Model.X n} {j h : Model.X n → ℝ}

theorem WeakInverse.bounded_target (hD : WeakInverse K E r d D j h ψ)
    (hk : K ⊆ closedBall 0 r) (he : Model.body E) (hM : ∀ y ∈ E, ‖y‖ ≤ M) :
    IntegrableOn D E ∧ ∀ᵐ z ∂volume.restrict E, ‖D z‖ ≤ r + M := by
  have hb : ∀ᵐ z ∂volume.restrict E, ‖D z‖ ≤ r + M := by
    filter_upwards [hD.inside, ae_restrict_mem he.1.measurableSet] with z hz he'
    have hl := hk hz
    rw [mem_closedBall, dist_zero_right] at hl
    calc
      _ = ‖z + D z - z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖z + D z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hl (hM z he')
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]; exact he.1.measure_lt_top⟩
  exact ⟨(integrable_const (r + M)).mono' hD.meas.aestronglyMeasurable hb,hb⟩

end Crossing.Contact
end
