module

public import Frontier.CollarStationaryTrace

@[expose] public section

/-! Boundary displacement test for stationary approximants with a uniform
quadratic supporting ball modulus and a fixed regularisation budget. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem weighted_collar_test_of_stationary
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
    {d : ℝ} (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d) :
    let p := slope (envelope K) u δ
    WeightedDisplacementTest K (gradient Φ ∘ p) (traceDiv (collarField ∘ p)) d
      (weightedCollarScale n c r a (collarStationaryBound a M A)) :=
  weighted_collar_test_of_trace hn h.1 hr hu hl hc hch hδ hδ' ht hd
    (collar_stationary_trace hn h hg hm hu hl hδ hreg ha hi)
    ha hi he hf (by unfold collarStationaryBound; positivity) hdef

end Crossing.Contact
end
