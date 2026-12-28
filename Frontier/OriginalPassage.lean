import Frontier.RegularPassage
import Frontier.McCannExistence

/-! The test family is chosen only after the actual dual and Hessian. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p u : Model.X n → Model.X n}
  {φ g : Model.X n → ℝ} {a : ℝ} {L : ℝ≥0}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- Both parts of the compensated passage for the *same* inverse jet.
The spatial measure is characterized by variational perimeter on open sets. -/
def InversePassage (E : Set (Model.X n)) (ψ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop :=
  ∀ (T : ℕ → Model.X n × Model.X n → Model.X n) (f : Model.X n → ℝ) (A B C : ℝ),
    (∀ j, ContDiff ℝ 1 (T j)) →
    (∀ j t, ‖T j t‖ ≤ B) → (∀ j t, ‖fderiv ℝ (T j) t‖ ≤ A) →
    (∀ j z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace (T j) z y Q| ≤ C * inverseCost z Q) →
    (∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) →
    (∀ (μ : Measure (Model.X n)), IsPerimeterMeasure E μ →
      ∀ (k : Model.X n → ℝ), Measurable k → (∃ R, ∀ y, |k y| ≤ R) →
      (∀ j z y ν, ‖ν‖ = 1 →
        k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z))) →
      IntegrableOn f E ∧ (∫ y, k y ∂μ) ≤ C * inverseLoss E ψ U + ∫ y in E, f y) ∧
    ((∀ j z y, ‖T j (z,y)‖ ≤ C * (1-‖normal z‖)) →
      IntegrableOn f E ∧ |∫ y in E, f y| ≤ C * inverseLoss E ψ U)

theorem ZeroScalePair.passage (h : ZeroScalePair K E p φ H U) (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (ha : (volume.restrict K).map p ≪ volume) :
    InversePassage E (dualValue φ) U := by
  have hh := h.forward_hessian.filter_mono ha.ae_le
  rw [← h.backward] at hh
  have hd := ae_of_ae_map (gradient_measurable _).aemeasurable hh
  have hp := (hd.and h.right).mono fun _ hy => And.intro hy.1.1 hy.2
  intro T f A B C hs hb hA hD hl
  constructor
  · rintro μ hμ k hk ⟨R,hR⟩ hν
    exact compensated_perimeter_family hn he hv hμ hk hR hs hb hA hD hν
      h.convex hp h.inverse_hessian hl
  intro hν
  exact compensated_absolute_family hn he hv hs hb hA hD hν h.convex hp h.inverse_hessian hl

end Crossing.Contact
end
