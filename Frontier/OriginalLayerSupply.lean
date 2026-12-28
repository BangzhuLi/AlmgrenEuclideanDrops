import Frontier.LayerCutoff
import Frontier.LayerFluxApproximation
import Frontier.LayerFluxExclusion
import Frontier.OriginalLifted
import Frontier.OriginalBoundaryBudget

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


/-- Recover the very same cutoff in the conclusion. -/
theorem LayerCutoff.witness_same (P : LayerCutoff K t A B)
    (hC : 0 ≤ C) (hL : LipschitzWith L s)
    (hmatch : ∀ x ∈ interior K, s (p x) = P.τ (x+t))
    (hs : ∀ q, |s q| ≤ C * reciprocalW q ^ 2)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ C * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) :
    ∃ w : LayerFluxWitness K p t (max A (16*C)) B, w.τ = P.τ := by
  obtain ⟨Y,hY⟩ := exists_layer_flux_approx hL hC hs hD (le_max_right A (16*C))
  refine ⟨⟨P.τ,s,Y,hY,P.cover,P.smooth,fun y => (P.bound y).trans (le_max_left _ _),
    fun y => (P.grad y).trans (le_max_left _ _),hL.continuous.measurable,
    hL.ae_differentiableAt,?_,hmatch,P.clip,P.grad_clip⟩,rfl⟩
  have hle : C ≤ max A (16*C) := (show C ≤ 16*C by linarith only [hC]).trans (le_max_right _ _)
  filter_upwards [hD] with q hq
  intro v
  exact (hq v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (Real.sqrt_nonneg _))

theorem LayerCutoff.original_witness {u : Model.X n → Model.X n}
    (P : LayerCutoff K t A B)
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (hR : 0 < R) (hK : K ⊆ closedBall (0 : Model.X n) R)
    (hc : 0 < c) (hch : QuadraticSupport K c)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K) :
    let C := 8 * liftedScale (W (1/(2*c))) R r
    ∃ w : LayerFluxWitness K (slope (envelope K) u 0) t (max A (16*C)) B,
      w.τ = P.τ := by
  intro C
  obtain ⟨D,s,hL,heq,hs,hd⟩ := original_lifted_supply n hn hk hr hi hR hK hc hch hu hl
    P.τ t P.inside P.zero P.mono
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (liftedScale_pos (W_pos _) hR.le).le
  exact P.witness_same hC hL heq hs hd

end Crossing.Contact
end
