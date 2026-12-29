module

public import Frontier.SlopeCollar
public import Frontier.AlignedRoof

@[expose] public section

/-! Apply the collar limit to both directions of the actual paired
transport, using one subsequence on all compact cores. -/
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian OAI.WeakMTWTransport
variable {n : ℕ} {K : Set (Model.X n)} {a : Model.X n}
  {S E : ℕ → Set (Model.X n)}
  {P u : ℕ → Model.X n → Model.X n} {η δ : ℕ → ℝ}
  {φ Φ ψ : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℕ → ℝ≥0} {b : ℕ → Model.X n}
  {g : Model.X n → ℝ} {v : ℝ}

/-- The moving graph can be aligned on *all* compact cores using only
the signed collar, the realized transports and the product limit.
No prior regularity of a limiting slope field is an input. -/
theorem convex_min_collar_transport_core
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hd : ∀ j, δ j ∈ Ioc (0:ℝ) 1)
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) (δ j))
    (ht : ∀ j, TransportConclusion volume (S j) (E j) (P j)
      (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (h : DisplacementProductLimit S
      (fun j x => gradient (Φ j) (P j x) - b j) atTop K a) :
    ∃ (k : ℕ → ℕ) (p : Model.X n → Model.X n), StrictMono k ∧
      ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => P (k j)) p atTop (interior K) ∧
      ∀ C : Set (Model.X n), IsCompact C → C ⊆ interior K →
        (∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
          IsSubgradientOn (ψ (k j)) univ (x + a + b (k j)) r → ‖r‖ ≤ M) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
          IsSubgradientOn (ψ (k j)) univ (x + a + b (k j)) r → ‖r - p x‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S (k j)),
          x ∈ C → ‖gradient (Φ (k j)) (P (k j) x) - b (k j) - x - a‖ < ε) := by
  have hHaus := hausdorff_of_signed_collars hn hm.1 hη hpos hlo hhi
  obtain ⟨_,_,hb⟩ := LiMath.Analysis.bounded_of_hausdorff hm.1.1
    (hm.1.2.2.mono interior_subset) (fun j => (hs j).1)
    (fun j => (hs j).2.2.mono interior_subset) hHaus
  obtain ⟨k,p,hk,hp,hp'⟩ := convex_min_slope_subsequence (δ := δ) hn hv hg hm hs hHaus hu
    (fun j => ⟨(hd j).1.le,(hd j).2⟩)
  have hPl : TendstoLocallyUniformlyOn (fun j => P (k j)) p atTop (interior K) := by
    simp only [heq]
    exact hp'
  have hk' : DisplacementProductLimit (fun j => S (k j))
      (fun j x => gradient (Φ (k j)) (P (k j) x) - b (k j)) atTop K a :=
    fun f G hf hfc hG hGc => (h f G hf hfc hG hGc).comp hk.tendsto_atTop
  refine ⟨k,p,hk,hp,hPl,?_⟩
  intro C hc hcu
  exact roof_transport_core_control (fun j => hs (k j)) (fun j => hb (k j))
    (fun j => hu (k j)) (fun j => hd (k j)) (fun j => heq (k j))
    (fun j => ht (k j)) hk' hp hPl hc hcu

end Crossing.Contact
end