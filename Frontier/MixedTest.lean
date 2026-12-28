import Frontier.MixedLocal

/-! Recover a single distributional mixed derivative, with its sign and factor. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem polarized_hessian_test (hp : LocallyLipschitzOn (interior S) ψ)
    (hV : V ⊆ interior S)
    {α β γ : Measure (Model.X n)}
    (h₁ : DirectionalMeasureOn V (gradient ψ) v v α)
    (h₂ : DirectionalMeasureOn V (gradient ψ) w w β)
    (h₃ : DirectionalMeasureOn V (gradient ψ) (v+w) (v+w) γ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    ((∫ y, f y ∂γ) - (∫ y, f y ∂α) - (∫ y, f y ∂β)) / 2 =
      ∫ y, fderiv ℝ (fderiv ℝ f) y v w * ψ y := by
  obtain ⟨hvw,evw⟩ := local_gradient_pair hp hf hc (hs.trans hV) v w
  obtain ⟨hwv,ewv⟩ := local_gradient_pair hp hf hc (hs.trans hV) w v
  have hsym (y : Model.X n) :
      fderiv ℝ (fderiv ℝ f) y w v = fderiv ℝ (fderiv ℝ f) y v w :=
    (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) w v
  simp_rw [hsym] at evw
  rw [mixed_directional_test h₁ h₂ h₃ (hf.of_le (by norm_num)) hc hs,
    integral_add hvw hwv,neg_add,evw,ewv]
  ring

end Crossing.Contact
end
