module

public import Frontier.CollarBounds
public import Frontier.AlignedBudget

@[expose] public section

/-! A stationary approximant provides the full boundary component of
the aligned estimate. The remaining assumptions concern the interior. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem aligned_collar_of_stationary {F Ω : Set (Model.X n)} {τ D₀ G₀ H₀ A₀ d : ℝ}
    (hF : Model.body F)
    (hn : 1 ≤ n) (h : StationaryGeometry g K b)
    (hg : ConvexOn ℝ K g) (hm : ∀ y ∈ K, b - g y ≤ M)
    (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {A : ℝ} (hreg : (B:ℝ) * δ^2 ≤ A)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (ha : 0 < a) (hi : closedBall x a ⊆ K)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hhi : K ⊆ {y | signedSupport F y ≤ τ})
    (hτ : τ ≤ collarWidth c a (collarStationaryBound a M A)) (hδ'' : δ^2 ≤ τ)
    (hE : MeasurableSet E)
    (hT : Measurable T) (hinv : LeftInvOn T (slope (envelope K) u δ) K)
    (hv : IsOpen Ω) (hcv : Convex ℝ Ω) (hnv : Ω.Nonempty)
    (hR : 0 ≤ C) (hrΩ : ∀ x ∈ Ω, ‖x‖ ≤ C) (hA : 0 ≤ A₀) (hD : 0 ≤ D₀)
    (t : Model.X n)
    (hcore : ∀ᵐ y ∂volume.restrict K, y ∈ {v | signedSupport F v ≤ -τ} →
      gradient Φ (slope (envelope K) u δ y) + -t ∈ Ω)
    (hgrad : InteriorGradientApprox Ω
      (((fun z => z + -t) '' E).indicator (fun y => y - T (gradient ψ (y+t)))) A₀ D₀ G₀ H₀ d) :
    let p := slope (envelope K) u δ
    let C₀ := collarStationaryBound a M A
    HasAlignedCollarData K (gradient Φ ∘ p) d (W (1/(2*c)))⁻¹ (4*C₀)
      (weightedCollarScale n c r a C₀)
      (4 * mixedPoincareConstant n C A₀ * ((D₀^2+D₀)*G₀ + H₀)) := by
  intro p C₀
  have ht' := collar_stationary_trace hn h hg hm hu hl hδ hreg ha hi
  have hC : 0 ≤ C₀ := by unfold C₀ collarStationaryBound; positivity
  obtain ⟨hbd,hpos⟩ := collar_divergence_bounds hn hF h.1 hu hl hc hch hδ hδ'
    ht' ha hi hC hhi hτ hδ''
  have hw := weighted_collar_test_of_stationary hn h hg hm hr hu hl hc hch hδ hδ' hreg
    ht hd ha hi he hf hdef
  exact aligned_collar_data_of_gradient h.1 hE ht hT hinv hv hcv hnv hR hrΩ hA hD
    (collar_trace_measurable p).aestronglyMeasurable hbd hpos hw t hcore hgrad

end Crossing.Contact
end
