import Frontier.InteriorDeficit
import Frontier.InteriorStress

/-! The original weight b=1/R is used throughout the integral. The
metric and Jacobian conditions are proved for the actual zero-scale maps.
The closed stress and divergence are computed by the formula for the outer normal. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
variable {n : ℕ} {a : ℝ} {N : Model.X n → Model.X n} {K E : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {φ ψ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The original static inequality conditional on the existence of the
transport pair, the boundary data and the forward part of the proof.
The inverse integral and actual weighted inverse trace are both handled. -/
theorem zero_scale_paired_deficit (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hH : Measurable H) (hdφ : ∀ᵐ z ∂volume, HessianAt φ (H z) z) :
    let f := fun x => a - g x
    let p := slope (envelope K) u 0
    let Z := normal ∘ p
    let b := fun x => (radius (envelope K) u x)⁻¹
    (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E →
    (∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x) →
    IntegrableOn (fun x =>
      forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) - pairing Z id f 0 x) K volume →
    (∫ x in K, forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) -
      pairing Z id f 0 x) ≤ (∫ x in K, inner ℝ (gradient g x) (gradient φ (p x) - x)) →
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
    0 ≤ reducedInverseDeficit K E p ψ H U b ∧
    reducedInverseDeficit K E p ψ H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  intro f p Z b hpush hleft hw hforward
  obtain ⟨hd,hm,_⟩ := closed_contact_stress hn hk hc hu hl hN ho hlaw hg
  have hf : ConcaveOn ℝ K f := (concaveOn_const a hk.2.1).sub hg'
  exact interior_paired_deficit hn hk hu hl hlaw hf he hv hφ hU hH hdφ
    hpush hleft hd hm hw hforward

end Crossing.Contact
end
