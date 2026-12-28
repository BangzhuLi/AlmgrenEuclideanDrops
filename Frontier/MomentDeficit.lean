import Frontier.UncappedMass
import Frontier.ZeroScaleDeficit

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
transport pair and the original boundary data. Only a first moment is
required on the target. No stress inequality is assumed.
The inverse integral and actual weighted inverse trace are both handled. -/
theorem zero_scale_paired_deficit_of_moment (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hE : IntegrableOn id E volume)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hH : Measurable H) (hdφ : ∀ᵐ z ∂volume, HessianAt φ (H z) z) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E →
    (∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x) →
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
    0 ≤ reducedInverseDeficit K E p ψ H U b ∧
    reducedInverseDeficit K E p ψ H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  intro p b hpush hleft
  let f := fun x => a - g x
  let Z := normal ∘ p
  let Y := gradient φ ∘ p
  have hp := (interior_slope_geometry hn hk hu hl).2.1
  have hy : AEMeasurable Y (volume.restrict K) := (gradient_measurable φ).comp_aemeasurable hp
  have hi : Integrable id ((volume.restrict K).map Y) := by
    unfold Y
    rw [hpush]
    exact hE
  have hY : IntegrableOn Y K volume := (integrable_map_measure hi.1 hy).mp hi
  obtain ⟨hw,_,hb⟩ := forward_mass_uncapped hn hk hu hl hc hN ho hlaw hg hg' hφ hdφ hY
  obtain ⟨_,_,hstress⟩ := closed_contact_stress hn hk hc hu hl hN ho hlaw hg
  obtain ⟨hid,hid'⟩ := hstress id 1 LipschitzWith.id.lipschitzOnWith
  refine zero_scale_paired_deficit hn hk hu hl hc hN ho hlaw hg hg' he hv hφ hU hH hdφ
    hpush hleft (hw.sub hid) ?_
  have hgc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.continuous.comp (hg.continuous_fderiv (by decide))
  obtain ⟨M,hM⟩ := hk.1.exists_bound_of_continuousOn hgc.continuousOn
  have hI : IntegrableOn (fun x => inner ℝ (gradient g x) (Y x)) K volume := by
    refine (hY.norm.const_mul M).mono' (continuous_inner.comp_aestronglyMeasurable
      (hgc.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hk.1.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _))
  have hI' : IntegrableOn (fun x => inner ℝ (gradient g x) x) K volume :=
    (hgc.inner continuous_id).continuousOn.integrableOn_compact hk.1
  change (∫ x in K, forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) -
    pairing Z id f 0 x) ≤ ∫ x in K, inner ℝ (gradient g x) (Y x - x)
  simp_rw [inner_sub_right]
  rw [integral_sub hw hid,integral_sub hI hI',hid']
  exact sub_le_sub hb le_rfl

end Crossing.Contact
end
