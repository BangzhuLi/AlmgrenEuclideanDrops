import LiMath.Measure.FibreResample
import Frontier.Hessian
import Frontier.Model

/-! Conditional laws of normalized volume on the original convex body. -/
open scoped ProbabilityTheory
open Set MeasureTheory ProbabilityTheory LiMath.Measure.Fibres
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}

abbrev bodyProbability (K : Set (Model.X n)) :=
  normalized (volume.restrict K)

theorem bodyProbability_isProbability (hk : Model.body K) :
    IsProbabilityMeasure (bodyProbability K) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.1.measure_lt_top⟩
  apply normalized_probability
  rw [Measure.restrict_apply_univ]
  exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume hk.2.2)
    (measure_mono interior_subset)).ne'

theorem bodyProbability_eq (K : Set (Model.X n)) :
    bodyProbability K = (volume K)⁻¹ • volume.restrict K := by
  rw [bodyProbability,normalized,Measure.restrict_apply_univ]

theorem gradient_fibre_diagonal_of_disintegration (hk : Model.body K)
    (κ : Kernel (Model.X n) (Model.X n)) [IsMarkovKernel κ]
    (hκ : (bodyProbability K).map (gradient g) ⊗ₘ κ =
      (bodyProbability K).map (fun x => (gradient g x,x))) :
    (∀ ρ : Measure (Model.X n × Model.X n), ρ.map Prod.fst = volume.restrict K →
      ρ.map Prod.snd = volume.restrict K →
      (∀ᵐ z ∂ρ, gradient g z.1 = gradient g z.2) →
      ρ = (volume.restrict K).map (fun x => (x,x))) ↔
      ∀ᵐ y ∂(bodyProbability K).map (gradient g),
        ∃ x : Model.X n, κ y = Measure.dirac x := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.1.measure_lt_top⟩
  refine (unique_on_fibres_normalized_iff (volume.restrict K) (gradient g) ?_).trans
    (unique_on_fibres_iff_dirac_of_graph_law (Crossing.Alex.gradient_measurable g) κ hκ)
  rw [Measure.restrict_apply_univ]
  exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume hk.2.2)
    (measure_mono interior_subset)).ne'

end Crossing.Contact
end
