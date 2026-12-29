module

public import Frontier.AlignedCore
public import Frontier.DoubleTransport

@[expose] public section

/-! Interface to actual regularized transports. The preliminary translations
may vary or diverge. There is no need to rebuild potentials or to require
measurability of a slope as an additional input. -/
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)} {a : Model.X n} {ε : ℝ}
  {S E : ℕ → Set (Model.X n)} {p : Model.X n → Model.X n}
  {P : ℕ → Model.X n → Model.X n}
  {φ Φ ψ : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℕ → ℝ≥0} {b : ℕ → Model.X n}

/-- The relative derivative contained in the transport already supplies
a full-measure continuous restriction. -/
theorem transport_backward_support
    {D F : Set (Model.X n)} {f g h : Model.X n → ℝ}
    {A B : Model.X n → Model.X n →L[ℝ] Model.X n} {l r : ℝ≥0}
    (hd : MeasurableSet D) (ht : TransportConclusion volume D F p f g h A B l r) :
    AEMeasurable (gradient g ∘ p) (volume.restrict D) ∧
      ∀ᵐ x ∂volume.restrict D, IsSubgradientOn h univ (gradient g (p x)) (p x) := by
  obtain ⟨J,hJ,hsub,hfull,hgood⟩ := core_of_ae hd ht.slope
  have hcont : ContinuousOn p J := fun x hx =>
    ((hgood x hx).1.mono hsub).continuousWithinAt
  have hm : AEMeasurable (gradient g ∘ p) (volume.restrict D) := by
    rw [← Measure.restrict_congr_set hfull]
    exact (gradient_measurable g).comp_aemeasurable (hcont.aemeasurable hJ)
  refine ⟨hm,?_⟩
  have ha : ∀ᵐ y ∂(volume.restrict D).map (gradient g ∘ p), DifferentiableAt ℝ h y := by
    rw [ht.push]
    exact ae_restrict_of_ae (ht.inverse_hessian.2.mono fun _ hy => hy.1)
  filter_upwards [ae_of_ae_map hm ha,ht.identities] with x hx he
  have hw : IsSubgradientOn h univ (gradient g (p x)) (gradient h (gradient g (p x))) :=
    ConvexProximal.gradient_subgradient ht.backward.1 hx.hasFDerivAt
  rwa [he.1] at hw

/-- Uniform control for the actual forward graph and every backward
subgradient over the translated core. Here `b j` is the translation
removed before taking the limit and `a` the residual displacement. -/
theorem transport_core_graph_control
    (hs : ∀ j, Model.body (S j))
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
    ((∀ x ∈ interior K, ∀ y ∈ interior K, x ≠ y → 0 < ⟪p x - p y, x-y⟫) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ C,
      IsSubgradientOn (ψ j) univ (gradient (Φ j) (P j x)) (P j x) →
      ‖gradient (Φ j) (P j x) - b j - x - a‖ < ε) := by
  let Q := fun j x => IsSubgradientOn (ψ j) univ (gradient (Φ j) (P j x)) (P j x)
  let R' := fun j x r => IsSubgradientOn (ψ j) univ (x + b j) r
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), Q j z :=
    (transport_backward_support (hs j).1.measurableSet (ht j)).2
  have hv (j : ℕ) : 0 < volume (S j) :=
    Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  have hm : ∀ j, ∀ z, Q j z → ∀ x ∈ C, ∀ r, R' j (x+a) r →
      0 ≤ ⟪x+a - (gradient (Φ j) (P j z) - b j),r - P j z⟫ := by
    intro j z hz x _ r hr
    rw [real_inner_comm,show x+a - (gradient (Φ j) (P j z) - b j) =
      x+a+b j - gradient (Φ j) (P j z) by abel]
    exact ConvexProximal.subgradient_monotone hr hz
  refine ⟨h.inverse_bounded hv hq hp hP hm hc hcu,
    fun _ hε => h.inverse_uniform hv hq hp hP hm hc hcu hε,?_⟩
  intro hstrict ε hε
  apply h.core_uniform hv hq hp hP hstrict _ hc hcu hε
  intro j x hx z hz
  rw [sub_sub_sub_cancel_right]
  exact ConvexProximal.subgradient_monotone hx hz

end Crossing.Contact
end
