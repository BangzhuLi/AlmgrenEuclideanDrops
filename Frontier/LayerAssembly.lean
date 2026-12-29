module

public import Frontier.LayerCutoff
public import Frontier.LayerFluxApproximation
public import Frontier.LayerFluxExclusion

@[expose] public section

/-! A single distance cutoff and a scalar extension determine the whole
family of witnesses, before the competitor's test field is selected. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {t : Model.X n} {p : Model.X n → Model.X n} {s : Model.X n → ℝ}
  {L : ℝ≥0} {A B C v c r R : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}


/-- Increasing the amplitude absorbs both the physical cutoff and the
loss of the uniform derivative constant under convolution. -/
theorem LayerCutoff.witness (P : LayerCutoff K t A B)
    (hC : 0 ≤ C) (hL : LipschitzWith L s)
    (hmatch : ∀ x ∈ interior K, s (p x) = P.τ (x+t))
    (hs : ∀ q, |s q| ≤ C * reciprocalW q ^ 2)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ C * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) :
    Nonempty (LayerFluxWitness K p t (max A (16*C)) B) := by
  obtain ⟨Y,hY⟩ := exists_layer_flux_approx hL hC hs hD (le_max_right A (16*C))
  refine ⟨⟨P.τ,s,Y,hY,P.cover,P.smooth,fun y => (P.bound y).trans (le_max_left _ _),
    fun y => (P.grad y).trans (le_max_left _ _),hL.continuous.measurable,
    hL.ae_differentiableAt,?_,hmatch,P.clip,P.grad_clip⟩⟩
  have hle : C ≤ max A (16*C) := (show C ≤ 16*C by linarith only [hC]).trans (le_max_right _ _)
  filter_upwards [hD] with q hq
  intro v
  exact (hq v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (Real.sqrt_nonneg _))

end Crossing.Contact
end
