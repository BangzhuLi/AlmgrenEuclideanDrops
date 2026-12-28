import LiMath.Measure.FibreResample
import Mathlib.Probability.Kernel.CondDistrib

/-! The criterion for ordinary regular conditional distributions. -/
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace LiMath.Measure.Fibres

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] {p : X → Y}

variable [StandardBorelSpace X] [Nonempty X]

theorem unique_self_coupling_iff (μ : Measure X) [IsFiniteMeasure μ] (hp : Measurable p) :
    (∀ π : Measure (X × X), π.map Prod.fst = μ → π.map Prod.snd = μ →
      (∀ᵐ z ∂π, p z.1 = p z.2) → π = μ.map (fun x => (x,x))) ↔
      ∀ᵐ y ∂μ.map p, ∃ x, condDistrib id p μ y = Measure.dirac x := by
  exact unique_on_fibres_iff_dirac_of_graph_law hp (condDistrib id p μ)
    (compProd_map_condDistrib hp.aemeasurable measurable_id.aemeasurable)

/-- Use normalized volume only in the conditional distributions.
The uniqueness problem itself keeps the original, unnormalized mass. -/
theorem unique_self_coupling_iff_normalized (μ : Measure X) [IsFiniteMeasure μ]
    (hp : Measurable p) (hμ : μ univ ≠ 0) :
    (∀ π : Measure (X × X), π.map Prod.fst = μ → π.map Prod.snd = μ →
      (∀ᵐ z ∂π, p z.1 = p z.2) → π = μ.map (fun x => (x,x))) ↔
      ∀ᵐ y ∂(normalized μ).map p, ∃ x, condDistrib id p (normalized μ) y = Measure.dirac x :=
  (unique_on_fibres_normalized_iff μ p hμ).trans (unique_self_coupling_iff (normalized μ) hp)

end LiMath.Measure.Fibres
end
