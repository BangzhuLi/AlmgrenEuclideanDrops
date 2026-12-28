import Frontier.TraceMeasure
import Frontier.TestComparison

/-! Local trace and directional representatives agree on every open overlap. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {ν : Measure (Model.X n)} [μ.Regular] [ν.Regular]

theorem measure_le_of_local_tests (ho : IsOpen V)
    (ht : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ V →
      (∫ y, f y ∂μ) = ∫ y, f y ∂ν)
    (hs : S ⊆ V) : μ S ≤ ν S := by
  rw [S.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hu => ?_
  refine (measure_mono (subset_inter hU hs)).trans ?_
  refine le_trans (open_measure_le_of_inner_tests (ν := ν) (hu.inter ho) ?_)
    (measure_mono inter_subset_left)
  exact fun g hg hc h => ht g hg hc (h.trans inter_subset_right)

theorem restrict_eq_of_local_tests (ho : IsOpen V)
    (ht : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ V →
      (∫ y, f y ∂μ) = ∫ y, f y ∂ν) :
    μ.restrict V = ν.restrict V := by
  apply Measure.ext
  intro T hT
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT]
  exact le_antisymm (measure_le_of_local_tests ho ht inter_subset_right)
    (measure_le_of_local_tests ho (fun f hf hc hs => (ht f hf hc hs).symm) inter_subset_right)

theorem TraceMeasureOn.unique_overlap (h : TraceMeasureOn V ψ μ)
    (k : TraceMeasureOn S ψ ν) (hv : IsOpen V) (hs : IsOpen S) :
    μ.restrict (V ∩ S) = ν.restrict (V ∩ S) := by
  apply restrict_eq_of_local_tests (hv.inter hs)
  intro f hf hc ht
  exact (h f hf hc (ht.trans inter_subset_left)).2.trans
    (k f hf hc (ht.trans inter_subset_right)).2.symm

theorem DirectionalMeasureOn.unique_overlap {Y : Model.X n → Model.X n}
    (h : DirectionalMeasureOn V Y v w μ) (k : DirectionalMeasureOn S Y v w ν)
    (hv : IsOpen V) (hs : IsOpen S) :
    μ.restrict (V ∩ S) = ν.restrict (V ∩ S) := by
  apply restrict_eq_of_local_tests (hv.inter hs)
  intro f hf hc ht
  exact (h f hf hc (ht.trans inter_subset_left)).2.trans
    (k f hf hc (ht.trans inter_subset_right)).2.symm

end Crossing.Contact
end
