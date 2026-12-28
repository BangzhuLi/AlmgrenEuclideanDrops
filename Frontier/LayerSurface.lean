import Frontier.LayerDomination
import Frontier.ReducedDensity
import Frontier.FlatHausdorff

/-! Euclidean surface measure on the reduced boundary. For this corollary
only an upper comparison is required, since the weight is nonnegative and
the constant is chosen before the target. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Measure.FlatHausdorff
variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {v : ℝ}

def reducedSurface (E : Set (Model.X n)) : Measure (Model.X n) :=
  ENNReal.ofReal (factor (n-1)) • rawReducedMeasure E

theorem raw_reduced_surface_domination (hn : 1 ≤ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (F : Set (Model.X n)) (μ : Measure (Model.X n)),
      Model.finitePerimeter F → volume F ≠ ⊤ → IsPerimeterMeasure F μ →
      rawReducedMeasure F ≤ ENNReal.ofReal D • μ := by
  obtain ⟨_,D,_,hD,H⟩ := reduced_Hausdorff_comparison hn
  refine ⟨D,hD,?_⟩
  intro F μ hf hfin hμ
  apply Measure.le_iff'.mpr
  intro T
  rw [rawReducedMeasure,Measure.restrict_apply'
      ((isPerimeterNormal_outerNormal hn hf hfin).borel hf),
    Measure.smul_apply,smul_eq_mul,← hμ.canonical hf]
  have h := (H hf hfin T).2
  rwa [indicatorGradient_variation hn hf hfin] at h

theorem HasLimitLayer.surface (h : HasLimitLayer g K v) (hn : 1 ≤ n) :
    HasLayerLaw g K v reducedSurface := by
  obtain ⟨D,hD,hbound⟩ := raw_reduced_surface_domination hn
  exact h.transfer_scaled hn _ hD.le (factor_pos (n-1)).le hbound

end Crossing.Contact
end
