module

public import Frontier.LayerAssembly
public import Frontier.RollingChord
public import Frontier.ChordPlane
public import Frontier.LiftedWeight

@[expose] public section

/-! Conditional reduction to the scalar slope extension. This interface has
no reference to competing sets, transport maps, energy or flux bounds. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {t : Model.X n} {p : Model.X n → Model.X n} {s : Model.X n → ℝ}
  {L : ℝ≥0} {A B C v c r R : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}


/-- The slope extension that the geometric part of the argument must prove.
The coefficient is fixed independently of the source, chart and shift. -/
def LayerSlopeExtension (n : ℕ) : Prop :=
  ∀ {K : Set (Model.X n)} {r R c : ℝ} {u : Model.X n → Model.X n} {δ : ℝ},
    1 ≤ n → Model.body K → 0 < r → InnerSpheres K r → 0 < R →
    K ⊆ closedBall (0 : Model.X n) R → 0 < c → QuadraticSupport K c →
    Supports (envelope K) u K → 0 < δ → δ ≤ 1 →
    ∀ (τ : Model.X n → ℝ) (t : Model.X n),
      (∀ x ∈ K, τ (x+t) ≤ 0) →
      (∀ x ∈ frontier K, τ (x+t) = 0) →
      (∀ x ∈ K, ∀ y ∈ K, τ (x+t) - τ (y+t) ≤ max 0 (signedSupport K x - signedSupport K y)) →
      let p := slope (envelope K) u δ
      let C := 8 * liftedScale (W (1/(2*c))) R r
      ∃ (L : ℝ≥0) (s : Model.X n → ℝ), LipschitzWith L s ∧
        (∀ x ∈ interior K, s (p x) = τ (x+t)) ∧
        (∀ q, |s q| ≤ C * reciprocalW q ^ 2) ∧
        (∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ C * (reciprocalW q)^2 *
          Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))

/-- The same constants work at every index and for every translation. -/
theorem CalibratedFailure.layer_supply_of_extension
    (h : CalibratedFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hr : 0 < r) (hi : ∀ j, InnerSpheres (S j) r)
    (hc : 0 < c) (hq : ∀ j, QuadraticSupport (S j) c)
    (hExt : LayerSlopeExtension n) : LayerFluxSupply h := by
  obtain ⟨A,B,hA,hB,hP⟩ := exists_layerCutoff hn hr
  let C := 8 * liftedScale (W (1/(2*c))) h.r r
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (liftedScale_pos (W_pos _) h.rpos.le).le
  refine ⟨max A (16*C),B,hA.trans_le (le_max_left _ _),hB.le,Eventually.of_forall ?_⟩
  intro j t
  obtain ⟨P⟩ := hP (S j) (h.failure.body j) (hi j) t
  obtain ⟨L,s,hL,hmatch,hs,hD⟩ := hExt hn (h.failure.body j) hr (hi j) h.rpos (h.outer j)
    hc (hq j) (h.graph j).supports (h.graph j).positive (h.graph j).unit
    P.τ t P.inside P.zero P.mono
  exact P.witness (p := h.chart j) hC hL hmatch hs hD

/-- The only geometric hypothesis on the limiting source is its chord
modulus. The slope extension is kept explicit as a separate premise. -/
theorem square_rate_of_layer_extension
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c)
    (hExt : LayerSlopeExtension n) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  by_contra h
  obtain ⟨C,r,E,S,d,η,ε,hC,hr,⟨w⟩,hch,hi⟩ :=
    calibrated_chord_rolling_failure_of_no_constant hn hv hg hm hc hq h
  have hn' : 1 ≤ n := by omega
  have hs := w.layer_supply_of_extension hn' hr hi hC hch hExt
  exact w.no_boundary_escape hn' hC hch hs (w.boundary_escape hn' hv hg hm hC hch)

/-- In dimension two the support modulus follows from convex minimality
for general convex potentials. Only the scalar extension remains explicit. -/
theorem plane_square_rate_of_layer_extension
    {g : Model.X 2 → ℝ} {K : Set (Model.X 2)}
    (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hExt : LayerSlopeExtension 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  obtain ⟨c,hc,hq⟩ := convex_min_plane_quadratic hv hg hm
  exact square_rate_of_layer_extension (by decide) hv hg hm hc hq hExt

end Crossing.Contact
end
