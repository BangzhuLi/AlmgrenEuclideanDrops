import Frontier.ReducedVariation
import Frontier.LayerSurface

/-! Extensionality for arbitrary null modifications, including a non-Borel
representative of a Lebesgue set. Only volume restrictions enter the two
choice predicates. The averaging representative therefore has the same limit. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E F : Set (Model.X n)}

theorem perimeterMeasure_congr_restriction (h : E =ᵐ[volume] F) :
    perimeterMeasure E = perimeterMeasure F := by
  let pick : (Measure (Model.X n) → Prop) → Measure (Model.X n) :=
    fun P => if a : ∃ μ, P μ then a.choose else 0
  change pick (IsPerimeterMeasure E) = pick (IsPerimeterMeasure F)
  apply congrArg pick
  funext μ
  unfold IsPerimeterMeasure Model.perimeterIn
  simp only [Measure.restrict_congr_set h]

theorem polarField_congr_restriction (h : E =ᵐ[volume] F) :
    polarField E = polarField F := by
  let pick : ((Model.X n → Model.X n) → Prop) → (Model.X n → Model.X n) :=
    fun P => if a : ∃ N, P N then a.choose else 0
  change pick (IsPerimeterNormal E (perimeterMeasure E)) =
    pick (IsPerimeterNormal F (perimeterMeasure F))
  rw [perimeterMeasure_congr_restriction h]
  apply congrArg pick
  funext N
  exact propext ⟨fun hp => hp.congr_volume h,fun hp => hp.congr_volume h.symm⟩

theorem reducedBoundary_congr_restriction (h : E =ᵐ[volume] F) :
    reducedBoundary E = reducedBoundary F := by
  rw [reducedBoundary,reducedBoundary,perimeterMeasure_congr_restriction h,
    polarField_congr_restriction h]

theorem reducedSurface_congr_restriction (h : E =ᵐ[volume] F) :
    reducedSurface E = reducedSurface F := by
  unfold reducedSurface rawReducedMeasure
  rw [reducedBoundary_congr_restriction h]

end Crossing.Contact
end
