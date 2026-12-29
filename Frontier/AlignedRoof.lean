module

public import Frontier.AlignedTransport
public import Frontier.UniformSlope

@[expose] public section

/-! Core estimates for the regularized roof maps. The lower modulus is
inherited from the common source radius, including when the good points
approach a fixed source location through varying bodies. -/
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)} {a : Model.X n} {B : ℝ}
  {S E : ℕ → Set (Model.X n)} {p : Model.X n → Model.X n}
  {P Y u : ℕ → Model.X n → Model.X n} {δ : ℕ → ℝ}
  {φ Φ ψ : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℕ → ℝ≥0} {b : ℕ → Model.X n}

/-- One can pass the lower modulus to the limit using paired source
points. No separate assertion that every core eventually lies inside
each moving source is needed. -/
theorem DisplacementProductLimit.roof_strong
    (h : DisplacementProductLimit S Y atTop K a)
    (hs : ∀ j, Model.body (S j)) (hb : ∀ j, S j ⊆ closedBall 0 B)
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hd : ∀ j, δ j ∈ Ioc (0:ℝ) 1)
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) (δ j))
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (x : Model.X n) (hx : x ∈ interior K) (y : Model.X n) (hy : y ∈ interior K) :
    (Real.sqrt (1 + B^2))⁻¹ * ‖x - y‖^2 ≤ ⟪p x - p y, x-y⟫ := by
  have hv (j : ℕ) := Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), z ∈ S j :=
    ae_restrict_mem (hs j).1.measurableSet
  obtain ⟨v,hv',hvx,_⟩ := h.paired_sequence hx hv hq
  obtain ⟨w,hw,hwy,_⟩ := h.paired_sequence hy hv hq
  have hvp := core_slope_tendsto isOpen_interior hp hP hx tendsto_id hvx
  have hwp := core_slope_tendsto isOpen_interior hp hP hy tendsto_id hwy
  have hu' := (hvx.sub hwy)
  refine le_of_tendsto_of_tendsto'
    ((hu'.norm.pow 2).const_mul (Real.sqrt (1+B^2))⁻¹)
    ((hvp.sub hwp).inner (𝕜 := ℝ) hu') ?_
  intro j
  simp only [id_eq,heq]
  exact envelope_slope_strong (hs j) (hb j) (hu j) (hd j).1 (hd j).2 (hv' j) (hw j)

/-- Uniform control of every inverse subgradient and source-a.e. forward
displacements. No monotonicity or a.e. graph identities are caller inputs. -/
theorem roof_transport_core_control
    (hs : ∀ j, Model.body (S j)) (hb : ∀ j, S j ⊆ closedBall 0 B)
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hd : ∀ j, δ j ∈ Ioc (0:ℝ) 1)
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) (δ j))
    (ht : ∀ j, TransportConclusion volume (S j) (E j) (P j)
      (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (h : DisplacementProductLimit S
      (fun j x => gradient (Φ j) (P j x) - b j) atTop K a)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (hc : IsCompact C) (hcu : C ⊆ interior K) :
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
      IsSubgradientOn (ψ j) univ (x + a + b j) r → ‖r‖ ≤ M) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
      IsSubgradientOn (ψ j) univ (x + a + b j) r → ‖r - p x‖ < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S j),
      x ∈ C → ‖gradient (Φ j) (P j x) - b j - x - a‖ < ε) := by
  obtain ⟨h1,h2,h3⟩ := transport_core_graph_control hs ht h hp hP hc hcu
  have hstrict : ∀ x ∈ interior K, ∀ y ∈ interior K, x ≠ y → 0 < ⟪p x - p y, x-y⟫ := by
    intro x hx y hy hne
    have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact lt_of_lt_of_le (by positivity) (h.roof_strong hs hb hu hd heq hp hP x hx y hy)
  refine ⟨h1,h2,?_⟩
  intro ε hε
  filter_upwards [h3 hstrict ε hε] with j hj
  filter_upwards [(transport_backward_support (hs j).1.measurableSet (ht j)).2] with x hx hxC
  exact hj x hxC hx

end Crossing.Contact
end
