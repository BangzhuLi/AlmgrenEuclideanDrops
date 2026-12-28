import Frontier.PerimeterMeasure
import Frontier.SignedFlux

/-! Paper I, compensated passage in variational perimeter notation.
Tests have bounded C¹ norms. No regularity of the target or global
Lipschitz bound on the paired inverse function appears in the interface. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n}
  {T : ℕ → Model.X n × Model.X n → Model.X n}
  {ψ φ : Model.X n → ℝ}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ} {L : ℝ≥0} {f : Model.X n → ℝ}

theorem compensated_perimeter_family (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ)
    (hk : Measurable k) (hk₁ : ∀ y, |k y| ≤ R)
    (hs : ∀ j, ContDiff ℝ 1 (T j))
    (hb : ∀ j t, ‖T j t‖ ≤ B) (ha : ∀ j t, ‖fderiv ℝ (T j) t‖ ≤ A)
    (hd : ∀ j z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace (T j) z y Q| ≤ C * inverseCost z Q)
    (hbound : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧ (∫ y, k y ∂μ) ≤ C * inverseLoss E ψ U + ∫ y in E, f y := by
  obtain ⟨σ,hσ⟩ := exists_fluxBoundary hn he hv
  have hT (j) := FluxTest.of_C1 (hs j) (hb j) (ha j) (hd j)
  have hi := flux_family_paired hn hσ he hv hk hk₁ hT hbound hφ hpair hU hl
  rw [hμ.unique (hσ.first he) he,integral_map measurable_fst.aemeasurable
    hk.aestronglyMeasurable]
  exact ⟨hi.fint,hi.slack⟩

theorem compensated_absolute_family (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hs : ∀ j, ContDiff ℝ 1 (T j))
    (hb : ∀ j t, ‖T j t‖ ≤ B) (ha : ∀ j t, ‖fderiv ℝ (T j) t‖ ≤ A)
    (hd : ∀ j z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace (T j) z y Q| ≤ C * inverseCost z Q)
    (hbound : ∀ j z y, ‖T j (z,y)‖ ≤ C * (1-‖normal z‖))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧ |∫ y in E, f y| ≤ C * inverseLoss E ψ U :=
  flux_family_absolute hn he hv (fun j => FluxTest.of_C1 (hs j) (hb j) (ha j) (hd j))
    hbound hφ hpair hU hl

end Crossing.Contact
end
