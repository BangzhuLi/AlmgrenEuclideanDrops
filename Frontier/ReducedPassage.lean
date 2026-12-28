import Frontier.ReducedVariation
import Frontier.SignedFlux
import Frontier.PairedFlux

/-! Paper I §9.1, compensated passage with a fixed bounded Borel
weight. The boundary measure is the variation of the distributional
gradient. The paired inverse-jet hypotheses are explicit. -/
open Set MeasureTheory Filter LiMath.Analysis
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
  {C A B R : ℝ} {L : ℝ≥0} {f : Model.X n → ℝ}

theorem reduced_flux_passage (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hk : Measurable k)
    (ha : ∀ y, |k y| ≤ R) (hT : ∀ j, FluxTest (T j) C A B)
    (hd : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧
      (∫ y in reducedBoundary E, k y ∂(indicatorGradient E).variation) ≤
        C * inverseLoss E ψ U + ∫ y in E, f y := by
  obtain ⟨σ,hs⟩ := exists_fluxBoundary hn he hv
  have h := flux_family_paired hn hs he hv hk ha hT hd hφ hpair hU hl
  refine ⟨h.fint,?_⟩
  rw [(hs.first he).reduced_variation hn he hv,
    integral_map measurable_fst.aemeasurable hk.aestronglyMeasurable]
  exact h.slack

theorem FluxTest.reduced_passage (h : FluxTest F C A B) (hn : 1 ≤ n)
    (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    (∫ y in reducedBoundary E, k y ∂(indicatorGradient E).variation) ≤
      C * inverseLoss E ψ U + ∫ y in E, fluxTrace F (gradient ψ y) y (U y) :=
  (reduced_flux_passage (T := fun _ => F) hn he hv hk ha (fun _ => h)
    (fun _ => hd) hφ hpair hU (Eventually.of_forall fun _ => tendsto_const_nhds)).2

end Crossing.Contact
end
