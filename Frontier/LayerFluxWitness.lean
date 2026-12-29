module

public import Frontier.LayerFluxLink
public import Frontier.LayerGraphIntegral
public import Frontier.CollarStationaryTrace
public import Frontier.ForcedSubsequence

@[expose] public section

/-! The regularity inputs are geometric. They prescribe no bound on a
transport, a flux integral, the asymmetry, or the total loss. -/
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

variable {g : Model.X n → ℝ} {v c : ℝ} {F G : ℕ → Set (Model.X n)}
  {d η ε : ℕ → ℝ} {t : Model.X n}

/-- A scalar distance cutoff in the shifted physical coordinates and its
extension to slopes. Both are selected before any field is tested. -/
structure LayerFluxWitness (K : Set (Model.X n)) (p : Model.X n → Model.X n)
    (t : Model.X n) (A B : ℝ) where
  τ : Model.X n → ℝ
  s : Model.X n → ℝ
  S : ℕ → Model.X n → ℝ
  approx : LayerFluxApprox s A S
  cover : ∀ y, (outerHeight K t y)^2 ≤ (τ y)^2
  smooth : ContDiff ℝ 1 τ
  bound : ∀ y, |τ y| ≤ A
  grad : ∀ y, ‖fderiv ℝ τ y‖ ≤ A
  meas : Measurable s
  diff : ∀ᵐ q ∂volume, DifferentiableAt ℝ s q
  deriv : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ A * (reciprocalW q)^2 *
    Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)
  agree : ∀ x ∈ interior K, s (p x) = τ (x+t)
  clip : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖
  grad_clip : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖

/-- A cost bound at a single translation controls the flux at precisely
that translation. Constants do not depend on the index or the test. -/
theorem CalibratedFailure.layer_flux_budget (h : CalibratedFailure g v K F G d η ε)
    (j : ℕ) (hn : 1 ≤ n) (hc : 0 < c)
    (hch : ∀ p w, Outer (G j) p w → ∀ y ∈ G j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hA : 0 < A) (hB : 0 ≤ B)
    (W₀ : LayerFluxWitness (G j) (h.chart j) t A B)
    (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ (outerHeight (G j) t y)^2) :
    (∫ y in F j, traceDiv V y) ≤ 8*A^2 * d j +
      layerPairConstant A B (collarStationaryBound h.a h.M 1) (W (1/(2*c))) *
        ((∫ x in G j, min 1 (‖h.forward j x-x-t‖^2)) + d j) := by
  have htrace := collar_stationary_trace hn (h.stationary j) (h.convex j) (h.bound j)
    (h.graph j).supports (h.graph j).lip (h.graph j).positive
    ((h.graph j).cost.trans (h.unit j)) h.apos (h.inball j)
  have hpair := (layer_graph_integral (τ := W₀.τ) (t := t) hn (h.failure.body j)
    (h.graph j).supports (h.graph j).lip hc hch (h.graph j).positive (h.graph j).unit
    (h.graph j).transport (h.graph j).defect htrace hA.le hB W₀.diff W₀.deriv
    W₀.agree (W₀.smooth.differentiable one_ne_zero) W₀.clip W₀.grad_clip W₀.meas).2
  have hflux := (h.layer_flux j hV (fun y => (hb y).trans (W₀.cover y))
    W₀.smooth hA W₀.bound W₀.grad W₀.approx).2.1
  let J₀ := ∫ x in G j, (h.graph j).J x
  have hJ : 0 ≤ J₀ := integral_nonneg_of_ae (h.graph j).defect.nonneg
  have hle := (le_add_of_nonneg_right hJ).trans_eq (h.graph j).total
  have hJle : J₀ ≤ d j :=
    (le_add_of_nonneg_left (h.graph j).defect.inverse_nonneg).trans_eq (h.graph j).total
  have hc₀ : 0 ≤ collarStationaryBound h.a h.M 1 := by
    have := h.apos
    unfold collarStationaryBound
    positivity
  have hw := W_pos (1/(2*c))
  have hpair₀ : 0 ≤ layerPairConstant A B (collarStationaryBound h.a h.M 1) (W (1/(2*c))) := by
    unfold layerPairConstant
    positivity
  refine hflux.trans (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity)) ?_)
  exact ((le_abs_self _).trans hpair).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJle) hpair₀)

end Crossing.Contact
end
