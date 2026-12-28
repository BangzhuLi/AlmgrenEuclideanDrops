import Frontier.C1TestRepresentation
import Frontier.ConvexDirectionalTest
import Frontier.JetParts

/-! The positive directional Hessian of a globally Lipschitz convex potential. -/
open Set MeasureTheory
open scoped NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ}

/-- A positive distributional directional derivative defines a regular measure. -/
theorem directional_measure_of_positive_test (Y : Model.X n → Model.X n)
    (v w : Model.X n) (h : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun y => fderiv ℝ f y v * inner ℝ (Y y) w) volume ∧
      ((∀ x, 0 ≤ f x) → 0 ≤ -∫ y, fderiv ℝ f y v * inner ℝ (Y y) w)) :
    ∃ μ : Measure (Model.X n), μ.Regular ∧ DirectionalMeasureOn univ Y v w μ := by
  let F := fun (f : Model.X n → ℝ) (y : Model.X n) => fderiv ℝ f y v * inner ℝ (Y y) w
  let J := fun f => -∫ y, F f y
  have hadd (f g : Model.X n → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
      (hg : ContDiff ℝ 1 g) (hd : HasCompactSupport g) : J (f + g) = J f + J g := by
    have he : F (f + g) = fun y => F f y + F g y := by
      funext y
      unfold F
      rw [fderiv_add (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y),
        add_apply, add_mul]
    unfold J
    have hi (f : Model.X n → ℝ) (h₁ : ContDiff ℝ 1 f) (h₂ : HasCompactSupport f) :
        Integrable (F f) volume := (h f h₁ h₂).1
    rw [he, integral_add (hi f hf hc) (hi g hg hd)]
    ring
  have hsmul (r : ℝ) (f : Model.X n → ℝ) (hf : ContDiff ℝ 1 f)
      (_ : HasCompactSupport f) : J (r • f) = r * J f := by
    have he : F (r • f) = fun y => r * F f y := by
      funext y
      unfold F
      rw [fderiv_const_smul (hf.differentiable one_ne_zero y),
        smul_apply, smul_eq_mul, mul_assoc]
    unfold J
    rw [he, integral_const_mul, mul_neg]
  obtain ⟨μ,hμ,he⟩ := c1_test_representation J hadd hsmul
    (fun f hf hc => (h f hf hc).2)
  exact ⟨μ,hμ,fun f hf hc _ => ⟨(h f hf hc).1,(he f hf hc).symm⟩⟩

/-- No differentiability, integrability, measure or density is supplied as input. -/
theorem convex_directional_measure {ψ : Model.X n → ℝ} {L : ℝ≥0}
    (hc : ConvexOn ℝ univ ψ) (hl : LipschitzWith L ψ) (v : Model.X n) :
    ∃ μ : Measure (Model.X n), μ.Regular ∧ DirectionalMeasureOn univ (gradient ψ) v v μ :=
  directional_measure_of_positive_test (gradient ψ) v v (fun _ => convex_directional_test hc hl v)

end Crossing.Contact
end
