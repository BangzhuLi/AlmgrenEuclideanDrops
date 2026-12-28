import Frontier.TestUnique

/-! The singular trace on an overlap is intrinsic. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {ν : Measure (Model.X n)}

theorem singular_restrict_congr [SigmaFinite μ] [SigmaFinite ν] (h : μ.restrict V = ν.restrict V) :
    (μ.singularPart volume).restrict V = (ν.singularPart volume).restrict V := by
  obtain ⟨A,hA,ha,hμ⟩ := (Measure.mutuallySingular_singularPart μ volume).symm
  obtain ⟨B,hB,hb,hν⟩ := (Measure.mutuallySingular_singularPart ν volume).symm
  have ht : volume (A ∪ B) = 0 := measure_union_null ha hb
  have hp : μ.singularPart volume (A ∪ B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_union_left) hμ
  have hq : ν.singularPart volume (A ∪ B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_union_right) hν
  rw [Measure.singularPart_eq_restrict hp ht,Measure.singularPart_eq_restrict hq ht,
    ← Measure.restrict_comm (hA.union hB),← Measure.restrict_comm (μ := ν) (hA.union hB),h]

theorem TraceMeasureOn.singular_overlap [μ.Regular] [ν.Regular] (h : TraceMeasureOn V ψ μ)
    (k : TraceMeasureOn S ψ ν) (hv : IsOpen V) (hs : IsOpen S) :
    (μ.singularPart volume).restrict (V ∩ S) = (ν.singularPart volume).restrict (V ∩ S) :=
  singular_restrict_congr (h.unique_overlap k hv hs)

end Crossing.Contact
end
