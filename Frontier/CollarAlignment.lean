module

public import Frontier.HorizontalAlignment
public import Frontier.SlopeCore
public import Frontier.HausdorffVolume

@[expose] public section

/-! A common alignment for successive regularized roof transports. We use the
actual derivative and pushforward certificates and two-sided source collars.
The analytic inputs are the interior estimate and the perimeter bound. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian OAI.WeakMTWTransport
variable {n : ℕ} {K : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)}
  {P u : ℕ → Model.X n → Model.X n} {η δ d : ℕ → ℝ}
  {φ Φ ψ : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℕ → ℝ≥0}
  {g : Model.X n → ℝ} {v B : ℝ}

theorem collar_transport_alignment
    (hn : 1 ≤ n) (hk : Model.body K) (hv : volume K = ENNReal.ofReal v)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (ht : ∀ j, TransportConclusion volume (S j) (E j) (P j)
      (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hd : Tendsto d atTop (𝓝 0))
    (he : InteriorDisplacementRate S (fun j => gradient (Φ j) ∘ P j) d (interior K)) :
    ∃ (k : ℕ → ℕ) (b : ℕ → Model.X n) (a : Model.X n), StrictMono k ∧
      (∀ j, b j ∈ E (k j)) ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (Φ (k j)) (P (k j) x) - b j) atTop K a ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -b j) '' E (k j))
        ((fun x => x+a) '' K))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (Φ (k j)) (P (k j) x) - b j - x - a‖^2))
        atTop (𝓝 0) := by
  have hH := hausdorff_of_signed_collars hn hk hη hpos hlo hhi
  have hnK := hk.2.2.mono interior_subset
  have hnS := fun j => (hs j).2.2.mono interior_subset
  obtain ⟨M,_,hM⟩ := bounded_of_hausdorff hk.1 hnK (fun j => (hs j).1) hnS hH
  have hD := symmDiff_of_hausdorff hk.1 hnK hk.2.1 (fun j => (hs j).1) hnS
    (fun j => (hs j).2.1) hH
  refine he.alignment hd hn hk hv (isCompact_closedBall 0 M) hM
    (fun j => (hs j).1.measurableSet) (fun _ _ => ?_)
    (fun j => (transport_backward_support (hs j).1.measurableSet (ht j)).1)
    (fun j => (ht j).push) hE hpE
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
    (fun _ => bot_le) (fun _ => measure_mono inter_subset_left)

end Crossing.Contact
end
