module

public import Frontier.Conjugate
public import Frontier.Hessian

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Applying restricted convex duality twice also bounds the forward
representative by the target radius. No inverse transport is supplied. -/
theorem pair_of_push {ν σ : Measure X} {φ : X → ℝ} {P E : Set X} {C R : ℝ≥0}
    (hp : P.Nonempty) (hp' : ∀ u ∈ P, ‖u‖ ≤ C) (hν : ∀ᵐ u ∂ν, u ∈ P)
    (he : ∀ y ∈ E, ‖y‖ ≤ R) (hσ : ∀ᵐ y ∂σ, y ∈ E)
    (hd : ∀ f : X → ℝ, ConvexOn ℝ univ f → ∀ᵐ x ∂ν, DifferentiableAt ℝ f x)
    (hd' : ∀ f : X → ℝ, ConvexOn ℝ univ f → ∀ᵐ x ∂σ, DifferentiableAt ℝ f x)
    (hc : ConvexOn ℝ univ φ) (hpush : ν.map (gradient φ) = σ) :
    ∃ Φ ψ : X → ℝ, ConvexOn ℝ univ Φ ∧ LipschitzWith R Φ ∧
      ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ ∧
      gradient Φ =ᵐ[ν] gradient φ ∧ ν.map (gradient Φ) = σ ∧ σ.map (gradient ψ) = ν ∧
      (∀ᵐ u ∂ν, gradient ψ (gradient Φ u) = u) ∧
      (∀ᵐ y ∂σ, gradient Φ (gradient ψ y) = y) := by
  obtain ⟨ψ, hψ, hl, hs⟩ := restricted_conjugate hc hp hp'
  have hb : ∀ y ∈ insert (0 : X) E, ‖y‖ ≤ R := by
    rintro y (rfl | hy)
    · simp
    · exact he y hy
  obtain ⟨Φ, hΦ, hl', hs'⟩ := restricted_conjugate hψ (insert_nonempty 0 E) hb
  have hdψ := hd' ψ hψ
  rw [← hpush] at hdψ hσ
  have hT := (gradient_measurable φ).aemeasurable (μ := ν)
  have hj : ∀ᵐ u ∂ν, gradient ψ (gradient φ u) = u ∧ gradient Φ u = gradient φ u := by
    filter_upwards [hν, hd φ hc, hd Φ hΦ, ae_of_ae_map hT hdψ,
      ae_of_ae_map hT hσ] with u hu hdu hdΦ hdy hy
    have h1 := gradient_eq_of_support hdy (hs u hu hdu)
    have h2 := hs' _ (mem_insert_of_mem _ hy) hdy
    rw [h1] at h2
    exact ⟨h1, gradient_eq_of_support hdΦ h2⟩
  have heq : gradient Φ =ᵐ[ν] gradient φ := hj.mono fun _ h => h.2
  have hinv : ∀ᵐ u ∂ν, gradient ψ (gradient Φ u) = u := by
    filter_upwards [hj] with u hu
    exact (congrArg (gradient ψ) hu.2).trans hu.1
  have hfor := (Measure.map_congr heq).trans hpush
  refine ⟨Φ, ψ, hΦ, hl', hψ, hl, heq, hfor, ?_, hinv, ?_⟩
  · rw [← hfor, Measure.map_map (gradient_measurable ψ) (gradient_measurable Φ)]
    exact (Measure.map_congr (show gradient ψ ∘ gradient Φ =ᵐ[ν] id from hinv)).trans
      Measure.map_id
  · rw [← hfor]
    apply (ae_map_iff (gradient_measurable Φ).aemeasurable
      (measurableSet_eq_fun ((gradient_measurable Φ).comp (gradient_measurable ψ))
        measurable_id)).mpr
    exact hinv.mono fun _ h => congrArg (gradient Φ) h

end Crossing.Alex
