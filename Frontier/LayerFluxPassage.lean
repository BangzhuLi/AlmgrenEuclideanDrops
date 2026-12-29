module

public import Frontier.LayerFluxSmooth

@[expose] public section

/-! First smooth the convex inverse potential at a fixed slope test,
then remove the slope smoothing using absolute continuity of the paired
slope law. Both operations preserve the same nonzero test flux. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)}
  {V q p : Model.X n → Model.X n} {τ s ψ φ Φ β J : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L R : ℝ≥0}
  {y z : Model.X n} {A B C w : ℝ} {D : Model.X n →L[ℝ] ℝ}
  {Q : Model.X n →L[ℝ] Model.X n}

variable {S : ℕ → Model.X n → ℝ}

/-- The sequence has no prescribed relation with the smoothings of the
inverse potential. Convergence is needed only at volume-a.e. slope. -/
structure LayerFluxApprox (s : Model.X n → ℝ) (A : ℝ) (S : ℕ → Model.X n → ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ 1 (S j)
  bound : ∀ j z, |S j z| ≤ A * (1 - ‖normal z‖^2)
  deriv : ∀ j z (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
    (∀ v, 0 ≤ inner ℝ (Q v) v) →
    |fderiv ℝ (S j) z (Q (normal z))| ≤ A * inverseCost z Q
  limit : ∀ᵐ z ∂volume, Tendsto (fun j => S j z) atTop (𝓝 (s z)) ∧
    Tendsto (fun j => fderiv ℝ (S j) z) atTop (𝓝 (fderiv ℝ s z))

/-- The directional derivative budget is sufficient for every symmetric
positive semidefinite test matrix, with the same coefficient. -/
theorem LayerFluxApprox.of_directional (hA : 0 ≤ A)
    (hs : ∀ j, ContDiff ℝ 1 (S j))
    (hb : ∀ j z, |S j z| ≤ A * (1 - ‖normal z‖^2))
    (hd : ∀ j z v, |fderiv ℝ (S j) z v| ≤ A * (reciprocalW z)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal z) v ^2))
    (hl : ∀ᵐ z ∂volume, Tendsto (fun j => S j z) atTop (𝓝 (s z)) ∧
      Tendsto (fun j => fderiv ℝ (S j) z) atTop (𝓝 (fderiv ℝ s z))) :
    LayerFluxApprox s A S :=
  ⟨hs,hb,fun j z _ hQ hp => layer_budget_derivative hQ hp hA (hd j z),hl⟩

theorem LayerFluxApprox.mono (h : LayerFluxApprox s A S) (hle : A ≤ B) :
    LayerFluxApprox s B S := by
  refine ⟨h.smooth,?_,?_,h.limit⟩
  · intro j z
    exact (h.bound j z).trans (mul_le_mul_of_nonneg_right hle
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_normal_lt_one z).le)))
  intro j z Q hQ hp
  exact (h.deriv j z Q hQ hp).trans
    (mul_le_mul_of_nonneg_right hle (inverse_cost_positive hQ hp))

theorem layer_flux_passage (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hT : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ (τ y)^2)
    (ht : ContDiff ℝ 1 τ) (hA : 0 < A) (ht₀ : ∀ y, |τ y| ≤ A)
    (ht₁ : ∀ y, ‖fderiv ℝ τ y‖ ≤ A)
    (ha : LayerFluxApprox s A S) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal (8*A^2) (4*A^2)
      (∫ y in E, traceDiv V y) (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => layerFluxDensity τ y (gradient ψ y) (s (gradient ψ y))
        (fderiv ℝ s (gradient ψ y)) (U y)) := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact he.measure_lt_top⟩
  obtain ⟨u,hs⟩ := convex_gradient_sequence hT.backward.1 hT.backward.2
  have h₁ j i := layer_flux_smooth he hf hV hb ht hA ht₀ ht₁
    (ha.smooth j) (ha.bound j) (ha.deriv j)
    (smooth_gradient_C1 (hs.1 i).1)
    (fun y => (smooth_gradient_psd (hs.1 i).1 (hs.1 i).2.1 y).1)
    (fun y v => by rw [real_inner_comm]; exact (smooth_gradient_psd
      (hs.1 i).1 (hs.1 i).2.1 y).2 v)
  have h₂ (j : ℕ) : LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal
      (8*A^2) (4*A^2) (∫ y in E, traceDiv V y) (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => layerFluxDensity τ y (gradient ψ y) (S j (gradient ψ y))
        (fderiv ℝ (S j) (gradient ψ y)) (U y)) := by
    refine LayerFluxPair.limit (h₁ j) hd.inverse_integrable ?_
    filter_upwards [ae_restrict_of_ae hT.inverse_hessian.2] with y hy
    obtain ⟨h₃,h₄⟩ := hs.2 y (U y) hy
    refine ⟨((inverseCost_continuous _).tendsto _).comp (h₃.prodMk_nhds h₄),?_⟩
    exact layerFluxDensity_tendsto h₃ (((ha.smooth j).continuous.tendsto _).comp h₃)
      ((((ha.smooth j).continuous_fderiv one_ne_zero).tendsto _).comp h₃) h₄
  refine LayerFluxPair.limit h₂ hd.inverse_integrable ?_
  have hlim := ha.limit.filter_mono hT.source.ae_le
  rw [← hT.backward_push] at hlim
  filter_upwards [ae_of_ae_map (gradient_measurable ψ).aemeasurable hlim] with y hy
  exact ⟨tendsto_const_nhds,layerFluxDensity_tendsto tendsto_const_nhds hy.1 hy.2
    tendsto_const_nhds⟩

end Crossing.Contact
end
