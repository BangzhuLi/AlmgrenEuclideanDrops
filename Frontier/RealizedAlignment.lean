module

public import Frontier.AlignedFamily
public import Frontier.SlopeFamily
public import Frontier.DefectPlan

@[expose] public section

/-! No distributional or limiting input beyond the shrinking collars
and loss. A single transport supplies the tests and the alignment. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian OAI.WeakMTWTransport
variable {n : ℕ} {K : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)}
  {P u : ℕ → Model.X n → Model.X n} {η δ d : ℕ → ℝ}
  {φ Φ ψ J : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℕ → ℝ≥0}
  {g : Model.X n → ℝ} {v B : ℝ}

theorem realized_transport_alignment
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
    (hlip : ∀ j, LipschitzOnWith (L₀ j) (u j) (S j))
    (hbE : ∀ j, Bornology.IsBounded (E j))
    (hD : ∀ j, TransportDefect (S j) (E j) (P j) (Φ j) (ψ j) (H j) (U j)
      (fun x => (height (envelope (S j)) (δ j) x * W (P j x))⁻¹) (J j))
    (hdef : ∀ j, inverseLoss (E j) (ψ j) (U j) + (∫ x in S j, J j x) = d j) :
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
  exact aligned_transport_family hn hv hg hm hs hη hpos hlo hhi hu hd heq ht hE hpE hl
    (interior_displacement_rate_of_transport hn hm.1 hs hη hlo hhi hu hlip hd heq ht
      hE hpE hbE hD hdef)

theorem defect_realized_compactness
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (he : ∀ j, Model.adm v (E j)) (hp : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hb : ∀ j, Bornology.IsBounded (E j))
    (hr : ∀ j, DefectRealized (S j) (E j) (d j))
    (hl : Tendsto d atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) := by
  unfold DefectRealized at hr
  choose L₀ u δ hu hs' hd hd' hr' using hr
  dsimp only at hr'
  choose L R φ Φ ψ H U J ht hD hdef using hr'
  obtain ⟨k,t,_,hk,_,_,_,hlim,_⟩ := realized_transport_alignment
    (δ := δ) (P := fun j => slope (envelope (S j)) (u j) (δ j))
    hn hv hg hm hs hη hpos hlo hhi hs' (fun j => ⟨hd j,hd' j⟩) (fun j => rfl)
    ht he hp hl hu hb hD hdef
  exact ⟨k,t,hk,hlim⟩

end Crossing.Contact
end
