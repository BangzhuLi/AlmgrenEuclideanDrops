import LiMath.Measure.Fibres
import Frontier.ConditionalVolume

/-! Point masses of the gradient-conditional law for normalized volume on K. -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}

theorem gradient_fibre_diagonal_iff (hk : Model.body K) :
    (∀ ρ : Measure (Model.X n × Model.X n), ρ.map Prod.fst = volume.restrict K →
      ρ.map Prod.snd = volume.restrict K →
      (∀ᵐ z ∂ρ, gradient g z.1 = gradient g z.2) →
      ρ = (volume.restrict K).map (fun x => (x,x))) ↔
      ∀ᵐ y ∂(bodyProbability K).map (gradient g),
        ∃ x : Model.X n, condDistrib id (gradient g) (bodyProbability K) y = Measure.dirac x := by
  exact gradient_fibre_diagonal_of_disintegration hk _ (compProd_map_condDistrib
    (Crossing.Alex.gradient_measurable g).aemeasurable measurable_id.aemeasurable)

end Crossing.Contact
end
