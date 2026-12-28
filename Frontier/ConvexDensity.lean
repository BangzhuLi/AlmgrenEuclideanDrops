import Frontier.ConvexDirectionalMeasure
import Frontier.JetHessian
import Frontier.Alexandrov

/-! One Borel Alexandrov field identifies the directional densities.
The exceptional set in the last line can depend on the direction. -/
open Set MeasureTheory
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {ψ : Model.X n → ℝ} {L : ℝ≥0}

theorem convex_directional_density (hc : ConvexOn ℝ univ ψ) (hl : LipschitzWith L ψ) :
    ∃ H : Model.X n → Model.X n →L[ℝ] Model.X n, Measurable H ∧
      (∀ᵐ x ∂volume, HessianAt ψ (H x) x) ∧
      ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
        DirectionalMeasureOn univ (gradient ψ) v v μ ∧
        ∀ᵐ x ∂volume, (μ.rnDeriv volume x).toReal = inner ℝ v (H x v) := by
  obtain ⟨H,hH,hj⟩ := ae_convex_hessian volume hc
  refine ⟨H,hH,hj,?_⟩
  intro v
  obtain ⟨μ,hμ,hm⟩ := convex_directional_measure hc hl v
  let : μ.Regular := hμ
  refine ⟨μ,hμ,hm,?_⟩
  simpa only [Measure.restrict_univ] using hm.hessian_density isOpen_univ H
    (by simpa only [Measure.restrict_univ] using hj)

end Crossing.Contact
end
