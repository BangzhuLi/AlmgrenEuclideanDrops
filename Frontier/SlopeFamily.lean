module

public import Frontier.SlopeInterior
public import Frontier.SlopeSupport
public import Frontier.HorizontalRate

@[expose] public section

/-! Uniform source testing in a two-sided signed collar. Neither smooth
stationarity nor a common bound on target diameters is needed. -/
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

theorem interior_displacement_rate_of_transport
    (hn : 1 ≤ n) (hk : Model.body K)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0))
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hlip : ∀ j, LipschitzOnWith (L₀ j) (u j) (S j))
    (hd : ∀ j, δ j ∈ Ioc (0:ℝ) 1)
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) (δ j))
    (ht : ∀ j, TransportConclusion volume (S j) (E j) (P j)
      (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hbE : ∀ j, Bornology.IsBounded (E j))
    (hD : ∀ j, TransportDefect (S j) (E j) (P j) (Φ j) (ψ j) (H j) (U j)
      (fun x => (height (envelope (S j)) (δ j) x * W (P j x))⁻¹) (J j))
    (hdef : ∀ j, inverseLoss (E j) (ψ j) (U j) + (∫ x in S j, J j x) = d j) :
    InteriorDisplacementRate S (fun j => gradient (Φ j) ∘ P j) d (interior K) := by
  intro V hV hvt hvs M hm hv hv'
  obtain ⟨r,hr⟩ := (signed_sublevel_compact hn hk 1).isBounded.subset_closedBall 0
  obtain ⟨t,ht',hi⟩ := core_inner_radius hn hk hη hlo hvt hvs
  obtain ⟨χ,b,s,hb,hχ,hflat⟩ := exists_slope_cut n (r/(2*t))
  obtain ⟨C,hC⟩ := exists_slope_control n (extensionScale n r) hb s
  refine ⟨slopeInteriorScale n C M r b B v,?_⟩
  filter_upwards [hi,hη.eventually (gt_mem_nhds zero_lt_one)] with j hj h₁
  intro f A ha b₀ hb₀
  have hsub : S j ⊆ closedBall 0 r := fun x hx => hr ((hhi j hx).trans h₁.le)
  have hvol : volume.real (E j) ≤ v :=
    (show volume.real (E j) = v by
      rw [measureReal_def,(hE j).2.2,ENNReal.toReal_ofReal (hE j).1.le]).le
  have hT := ht j
  have hD' := hD j
  rw [heq j] at hT hD' ⊢
  refine core_displacement (hs j) hsub (hlip j) (hu j) (hd j).1 (hd j).2
    (hbE j) (hE j).2.1 (hpE j) hvol hT hD' (hdef j) hC hχ ?_
    (hV.of_le (by simp)) hm hv hv' ha hb₀
  intro x _ hx
  exact hflat _ (core_slope_inball (hs j) hsub (hu j) _ ht' (hj x hx))

end Crossing.Contact
end
