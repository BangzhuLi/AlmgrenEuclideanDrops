import Frontier.CompactDirectional
import Frontier.FrameSquares

/-! Split the sum without assuming global finiteness of any direction. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {ι : Type*}

/-- On a possibly unbounded ambient space all summands are merely Radon.
No subtraction at infinity occurs. -/
theorem finite_directional_split (ρ : ι → Measure (Model.X n))
    [∀ i, IsLocallyFiniteMeasure (ρ i)] (s : Finset ι) :
    (∑ i ∈ s, ρ i) = (∑ i ∈ s, ρ i).singularPart volume +
      volume.withDensity (fun y => ∑ i ∈ s, (ρ i).rnDeriv volume y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Measure.singularPart_zero]
    rw [show (fun _ : Model.X n => (0 : ℝ≥0∞)) = 0 from rfl, withDensity_zero,add_zero]
  | @insert i s hi ih =>
    have hu : IsFiniteMeasureOnCompacts (∑ j ∈ s, ρ j) := by
      constructor
      intro K hK
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun j _ => hK.measure_lt_top
    have ha := Measure.haveLebesgueDecomposition_add (ρ i) volume
    have he : (fun y => ∑ j ∈ insert i s, (ρ j).rnDeriv volume y) =
        (ρ i).rnDeriv volume + fun y => ∑ j ∈ s, (ρ j).rnDeriv volume y := by
      funext y
      rw [Finset.sum_insert hi,Pi.add_apply]
    rw [he,Finset.sum_insert hi,Measure.singularPart_add,
      withDensity_add_left (Measure.measurable_rnDeriv _ _),add_add_add_comm,← ha,← ih]

end Crossing.Contact
end
