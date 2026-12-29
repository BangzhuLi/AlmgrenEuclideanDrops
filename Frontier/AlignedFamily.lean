module

public import Frontier.CollarAlignment
public import Frontier.ZeroAlignment
public import Frontier.AlignedHull

@[expose] public section

/-! One shift and one subsequence simultaneously for target volume,
the forward maps and every inverse subgradient on all interior cores. -/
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

theorem aligned_transport_family
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hd : ∀ j, δ j ∈ Ioc (0:ℝ) 1)
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) (δ j))
    (ht : ∀ j, TransportConclusion volume (S j) (E j) (P j)
      (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hl : Tendsto d atTop (𝓝 0))
    (he : InteriorDisplacementRate S (fun j => gradient (Φ j) ∘ P j) d (interior K)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n) (p : Model.X n → Model.X n), StrictMono k ∧
      ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => P (k j)) p atTop (interior K) ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (Φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (Φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ C : Set (Model.X n), IsCompact C → C ⊆ interior K →
        (∀ᶠ j in atTop, C ⊆ interior (S (k j))) ∧
        (∀ᶠ j in atTop, ∀ x ∈ C, x + t j ∈
          interior (convexHull ℝ (volume.restrict (E (k j))).support)) ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
          IsSubgradientOn (ψ (k j)) univ (x + t j) r → ‖r‖ ≤ M) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r,
          IsSubgradientOn (ψ (k j)) univ (x + t j) r → ‖r - p x‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S (k j)),
          x ∈ C → ‖gradient (Φ (k j)) (P (k j) x) - t j - x‖ < ε) := by
  let Y := fun j => gradient (Φ j) ∘ P j
  have hy (j) : AEMeasurable (Y j) (volume.restrict (S j)) :=
    (transport_backward_support (hs j).1.measurableSet (ht j)).1
  obtain ⟨i,b,a,hi,_,hprod,_,hcost⟩ := collar_transport_alignment hn hm.1 hm.2.1 hs
    hη hpos hlo hhi ht hE hpE hl he
  let c := fun j => a + b j
  have hz : DisplacementProductLimit (S ∘ i)
      (fun j x => Y (i j) x - c j) atTop K 0 :=
    DisplacementProductLimit.center (Y := Y ∘ i) (b := b) hprod
  obtain ⟨q,p,hq,hcp,hp,hcore⟩ := convex_min_collar_transport_core (S := S ∘ i)
    (P := P ∘ i) (u := u ∘ i) (δ := δ ∘ i) (η := η ∘ i) (b := c)
    hn hv hg hm (fun j => hs (i j)) (hη.comp hi.tendsto_atTop) (fun j => hpos (i j))
    (fun j => hlo (i j)) (fun j => hhi (i j)) (fun j => hu (i j))
    (fun j => hd (i j)) (fun j => heq (i j)) (fun j => ht (i j)) hz
  let k := i ∘ q
  let t := c ∘ q
  have hz' : DisplacementProductLimit (S ∘ k)
      (fun j x => Y (k j) x - t j) atTop K 0 :=
    fun f G hf hfc hG hGc => (hz f G hf hfc hG hGc).comp hq.tendsto_atTop
  have hvE (j) : volume (E j) = volume K := (hE j).2.2.trans hm.2.1.symm
  have hvS (j) : 0 < volume (S j) :=
    Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  refine ⟨k,t,p,hi.comp hq,hcp,hp,hz',?_,?_,?_⟩
  · exact DisplacementProductLimit.centered_targets (Y := Y ∘ k) (b := t) (E := E ∘ k)
      hz' hn hm.1 (fun j => (hE (k j)).2.1.1) (fun j => hvE (k j))
      (fun j => hy (k j)) (fun j => (ht (k j)).push)
  · have hw (j) (x) : Y (i j) x - b j - x - a = Y (i j) x - c j - x := by
      unfold c
      abel
    change Tendsto (fun j => ∫ x in S (i j), min 1 (‖Y (i j) x - b j - x - a‖^2))
      atTop (𝓝 0) at hcost
    simp only [hw] at hcost
    exact hcost.comp hq.tendsto_atTop
  · intro C hC hsub
    have hh := aligned_support_hull_core (Y := Y ∘ k) (b := t) (E := E ∘ k)
      hz' (fun j => hvS (k j)) (fun j => hy (k j)) (fun j => (ht (k j)).push) hC hsub
    refine ⟨hz'.source_core (fun j => hs (k j)) hC hsub,?_,?_⟩
    · simpa only [add_zero,Function.comp_apply] using hh
    · simpa only [add_zero,sub_zero,k,t,Function.comp_apply] using hcore C hC hsub

end Crossing.Contact
end
