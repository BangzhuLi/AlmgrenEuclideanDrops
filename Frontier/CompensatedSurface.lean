import Frontier.SurfacePassage

/-! Paper I, Lemma 9.1. Use a uniform bound on full first derivatives.
The same constant works in both conclusions. -/
open Set Metric MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n}
  {T : ℕ → Model.X n × Model.X n → Model.X n}
  {ψ φ : Model.X n → ℝ}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ} {f : Model.X n → ℝ}

theorem compensated_surface_sequence (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hk : Measurable k)
    (ha : ∀ y, |k y| ≤ R)
    (hs : ∀ j, ContDiff ℝ 1 (T j)) (hb : ∀ j t, ‖T j t‖ ≤ B)
    (hdiff : ∀ j t, ‖fderiv ℝ (T j) t‖ ≤ A)
    (hslope : ∀ j z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace (T j) z y Q| ≤ C * inverseCost z Q)
    (hd : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧
      (∫ y, k y ∂reducedSurface E) ≤
        C * inverseLoss E ψ U + (∫ y in E, f y) ∧
      ((∀ j z y, ‖T j (z,y)‖ ≤ C * (1-‖normal z‖)) →
        |∫ y in E, f y| ≤ C * inverseLoss E ψ U) := by
  have hT j := FluxTest.of_C1 (hs j) (hb j) (hdiff j) (hslope j)
  have h := surface_flux_passage hn he hv hk ha hT hd hφ hpair hU hl
  exact ⟨h.1,h.2,fun H => (flux_family_absolute hn he hv hT H hφ hpair hU hl).2⟩

theorem compensated_surface (hn : 1 ≤ n)
    (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hs : ContDiff ℝ 1 F) (hb : ∀ t, ‖F t‖ ≤ B)
    (hdiff : ∀ t, ‖fderiv ℝ F t‖ ≤ A)
    (hslope : ∀ z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace F z y Q| ≤ C * inverseCost z Q)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    IntegrableOn (fun y => fluxTrace F (gradient ψ y) y (U y)) E ∧
      (∫ y, k y ∂reducedSurface E) ≤
        C * inverseLoss E ψ U + (∫ y in E, fluxTrace F (gradient ψ y) y (U y)) ∧
      ((∀ z y, ‖F (z,y)‖ ≤ C * (1-‖normal z‖)) →
        |∫ y in E, fluxTrace F (gradient ψ y) y (U y)| ≤ C * inverseLoss E ψ U) := by
  have h := compensated_surface_sequence (T := fun _ => F)
    (f := fun y => fluxTrace F (gradient ψ y) y (U y))
    hn he hv hk ha (fun _ => hs) (fun _ => hb) (fun _ => hdiff)
    (fun _ => hslope) (fun _ => hd) hφ hpair hU
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact ⟨h.1,h.2.1,fun H => h.2.2 (fun _ => H)⟩

end Crossing.Contact
end
