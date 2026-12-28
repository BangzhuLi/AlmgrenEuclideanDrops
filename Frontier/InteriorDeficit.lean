import Frontier.InteriorUpper

/-! The original weight b=1/R is used throughout the integral. The
metric and Jacobian conditions are proved for the actual zero-scale maps.
Only source, boundary and forward transport obligations remain. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {φ ψ g f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The original static inequality conditional on the existence of the
transport pair, the boundary data and the forward part of the proof.
The inverse integral and actual weighted inverse trace are both handled. -/
theorem interior_paired_deficit (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hlaw : BoundaryLaw K f) (hf : ConcaveOn ℝ K f)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hH : Measurable H) (hdφ : ∀ᵐ z ∂volume, HessianAt φ (H z) z) :
    let p := slope (envelope K) u 0
    let Z := normal ∘ p
    let b := fun x => (radius (envelope K) u x)⁻¹
    (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E →
    (∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x) →
    IntegrableOn (traceDiv Z) K volume →
    (∫ x in K, traceDiv Z x) = (Model.perimeter K).toReal →
    IntegrableOn (fun x =>
      forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) - pairing Z id f 0 x) K volume →
    (∫ x in K, forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) -
      pairing Z id f 0 x) ≤ (∫ x in K, inner ℝ (gradient g x) (gradient φ (p x) - x)) →
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
    0 ≤ reducedInverseDeficit K E p ψ H U b ∧
    reducedInverseDeficit K E p ψ H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  intro p Z b hpush hleft hd hm hw hforward
  obtain ⟨hi,hp,ha,hb,hg⟩ := interior_slope_geometry hn hk hu hl
  have hmem : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have heq : (fun x => (height (envelope K) 0 x * W (p x))⁻¹) =ᵐ[volume.restrict K] b := by
    filter_upwards [hmem] with x hx
    exact congrArg Inv.inv (interior_radius_normal hn hk hu hl hx).2.1
  refine paired_deficit_of_geometry hn hk he hv hφ hU hi hp hH
    (ae_of_ae_map hp (hdφ.filter_mono ha.ae_le)) hpush hleft
    (hg.mono fun _ hx => ⟨hx.1,hx.2.1⟩) (hb.congr heq) ?_ hd hm hw hforward
  filter_upwards [hg,hmem,heq,hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet]
    with x hx hx' heq' hdu
  have hupper := interior_upper_at hn hk hu hl hlaw hf hx'
    (hdu.differentiableAt (mem_interior_iff_mem_nhds.mp hx')) hx.1
  refine ⟨hx.2.2.1,?_,?_,hupper⟩
  · rw [← heq']
    exact hx.2.2.2.1
  · rw [← heq']
    exact hx.2.2.2.2

end Crossing.Contact
end
