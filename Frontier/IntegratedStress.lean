module

public import Frontier.TransportBounds
public import Frontier.ComparisonPerimeter

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
open OAI.WeakMTWTransport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K E : Set X} {F f g φ Φ ψ : X → ℝ} {p Z : X → X} {L C R : ℝ≥0} {s : ℝ}
  {H U : X → X →L[ℝ] X}

/-- Combine the three integrals before estimating the perimeter. This form
keeps the direction of the forward Fatou inequality explicit. -/
theorem integrate_cancel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d i w t : Ω → ℝ} {P Q e a b : ℝ}
    (hd : Integrable d μ) (hi : Integrable i μ) (hw : Integrable w μ) (ht : Integrable t μ)
    (hc : ∀ᵐ x ∂μ, d x ≤ i x + (w x - t x))
    (hP : |(∫ x, d x ∂μ) - P| ≤ a)
    (hQ : (∫ x, i x ∂μ) ≤ Q)
    (he : (∫ x, w x - t x ∂μ) - b ≤ e) :
    -(a+b) ≤ Q - P + e := by
  have hh := integral_mono_ae hd (hi.add (hw.sub ht)) hc
  have hsum : (∫ x, d x ∂μ) ≤ (∫ x, i x ∂μ) + ∫ x, w x - t x ∂μ :=
    hh.trans_eq (integral_add hi (hw.sub ht))
  linarith only [hsum, (abs_le.mp hP).1, hQ, he]

variable {n : ℕ} {K E : Set (Model.X n)} {N p Z : Model.X n → Model.X n}
    {f g φ Φ ψ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {τ : Measure (Model.X n)} {A B T a : ℝ}

/-- R22 fixed-scale inequality for a single, already constructed pair of
Brenier potentials. No test sequence is provided as an input. -/
theorem fixed_transport_bound
    (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContDiff ℝ 2 g)
    (hkB : ∀ x ∈ K, ‖x‖ ≤ T)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (ha : ∀ᵐ x ∂volume.restrict K, ∃ b : ℝ,
      Applied (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap
        (U (gradient Φ (p x))).toLinearMap (fderiv ℝ Z x).toLinearMap
        (fderiv ℝ normal (p x)).toLinearMap b (f x) s)
    (hd : IntegrableOn (traceDiv Z) K volume)
    (hm : |(∫ x in K, traceDiv Z x) - (Model.perimeter K).toReal| ≤ a)
    (hstress : ∀ (ξ : Model.X n → Model.X n) (Q : ℝ) (J : ℝ≥0),
      LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
      IntegrableOn (pairing Z ξ f s) K volume ∧
      |(∫ x in K, pairing Z ξ f s x) - ∫ x in K, inner ℝ (gradient g x) (ξ x)| ≤
        B * (A * Q)) :
    IntegrableOn (fun x => inner ℝ (gradient g x) (gradient Φ (p x) - x)) K volume ∧
    -(a + B * (A * (R + T))) ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
      ∫ x in K, inner ℝ (gradient g x) (gradient Φ (p x) - x) := by
  obtain ⟨hi,hQ⟩ := inverse_transport_bound hk.measurableSet he hf hp ht
  obtain ⟨hj,hw,he'⟩ := forward_transport_bound hk hc hg hkB hp ht
    (ha.mono fun _ hx => by obtain ⟨b,hb⟩ := hx; exact ⟨_,_,b,hb⟩) hstress
  have hid := (hstress id T 1 LipschitzWith.id.lipschitzOnWith hkB).1
  refine ⟨hj,integrate_cancel hd hi hw hid ?_ hm hQ he'⟩
  filter_upwards [ha] with x hx
  obtain ⟨b,hb⟩ := hx
  exact stress_cancel hb

end Crossing.Contact
end
