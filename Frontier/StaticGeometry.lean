import Frontier.StaticDeficit

/-! Static paired Jacobians without a Lipschitz bound on the slope
or a diameter bound on the transport target. All derivatives in this
file are taken at the original, non-regularized fields. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian Crossing.MetricOT LiMath.Analysis
open LiMath.Geometry.StressMetric
variable {n : ℕ} {K E : Set (Model.X n)} {φ ψ f g b : Model.X n → ℝ}
    {p : Model.X n → Model.X n} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- A transport pair on full-measure cores. No prescription of the slope
on the boundary, and no smoothness of the inverse outside the target. -/
theorem unbounded_paired_jacobian (hk : Model.body K) (he : MeasurableSet E)
    (hi : InjOn p (interior K)) (hp : AEMeasurable p (volume.restrict K))
    (hg : ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ p x ∧
      ∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v)
    (hdφ : ∀ᵐ x ∂volume.restrict K, HessianAt φ (H (p x)) (p x))
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hpush : (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E)
    (hleft : ∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x) :
    ∀ᵐ x ∂volume.restrict K, ((H (p x)).comp (fderiv ℝ p x)).det = 1 ∧
      (U (gradient φ (p x))).comp ((H (p x)).comp (fderiv ℝ p x)) = fderiv ℝ p x := by
  have heq : volume.restrict (interior K) = volume.restrict K := by
    apply restrict_congr_set
    have hf : ∀ᵐ x ∂volume, x ∉ frontier K := ae_iff.mpr (by simpa using hk.2.1.addHaar_frontier volume)
    filter_upwards [hf] with x hx
    exact propext ⟨fun h => interior_subset h,fun h => by
      by_contra hn
      exact hx ⟨subset_closure h,hn⟩⟩
  have hy : AEMeasurable (gradient φ ∘ p) (volume.restrict K) :=
    (gradient_measurable φ).comp_aemeasurable hp
  have hyE := ae_restrict_mem (μ := volume) he
  rw [← hpush] at hU hyE
  have hh := hg.and (hdφ.and (hleft.and ((ae_of_ae_map hy hyE).and (ae_of_ae_map hy hU))))
  rw [← heq] at hh hpush ⊢
  obtain ⟨S,hS,hsub,hfull,hgood⟩ := core_of_ae isOpen_interior.measurableSet hh
  refine factored_identities (p := p) (G := fderiv ℝ p) (Y := gradient φ ∘ p)
    (q := gradient ψ) (U := U) H (fun v => (innerSL ℝ v).toLinearMap)
    hk.2.1.interior (by rw [interior_interior]; exact hk.2.2) hS hsub hfull
    (fun _ hx => (hgood _ hx).2.2.2.1) hi (fun _ hx => (hgood _ hx).2.2.1)
    hpush ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (hgood x hx).2.1.2.1.comp x (hgood x hx).1.1.hasFDerivAt.hasFDerivWithinAt
      (fun _ hz => (hgood _ hz).2.1.1)
  · rintro _ ⟨x,hx,rfl⟩
    apply (hgood x hx).2.2.2.2.2.1.mono
    rintro _ ⟨z,hz,rfl⟩
    exact (hgood z hz).2.2.2.2.1
  · exact fun _ hx => (hgood _ hx).1.1.hasFDerivAt.hasFDerivWithinAt
  · exact fun _ hx => (hgood _ hx).1.2
  · exact fun _ hx => (hgood _ hx).2.1.2.2.1

/-- Stress comparison at a genuine differentiability point, with zero shift. -/
theorem exact_applied_of_pair {x : Model.X n} {β r : ℝ}
    {A B : Model.X n →L[ℝ] Model.X n}
    (hp : DifferentiableAt ℝ p x)
    (hs : (fderiv ℝ p x).toLinearMap.IsSymmetric)
    (hpos : ∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v)
    (hA : HessianAt φ A (p x)) (hd : (A.comp (fderiv ℝ p x)).det = 1)
    (hu : B.comp (A.comp (fderiv ℝ p x)) = fderiv ℝ p x)
    (hb : 0 < β)
    (hl : Lower (fderiv ℝ p x).toLinearMap (fderiv ℝ (normal ∘ p) x).toLinearMap β)
    (ht : traceDiv (normal ∘ p) x - β ≤ r) :
    Applied (fderiv ℝ p x).toLinearMap A.toLinearMap B.toLinearMap
      (fderiv ℝ (normal ∘ p) x).toLinearMap (fderiv ℝ normal (p x)).toLinearMap β r 0 := by
  let G := (fderiv ℝ p x).toLinearMap
  have sp : SpectralPair G A.toLinearMap B.toLinearMap :=
    spectral_pair hs hpos hA.2.2.2.1 hA.2.2.1 hd (congrArg ContinuousLinearMap.toLinearMap hu)
  apply apply_shift
  · refine pointwise_of_spectral sp ?_ ?_ hl hb
    · rw [(normal_deriv _).fderiv]
      intro v w
      change inner ℝ ((W (p x))⁻¹ • Crossing.Jacobian.bend (p x) v) w =
        inner ℝ v ((W (p x))⁻¹ • Crossing.Jacobian.bend (p x) w)
      rw [real_inner_smul_left,real_inner_smul_right]
      exact congrArg ((W (p x))⁻¹ * ·) (bend_symm (p x) v w)
    · exact congrArg ContinuousLinearMap.toLinearMap
        (fderiv_comp x (normal_deriv _).differentiableAt hp).symm
  · rw [add_zero]
    exact ht

/-- Zero-error comparison using only the geometric slope inequalities and the
forward contribution in addition to a transport pair with genuine Hessians.
No matrix inverse, determinant, sign of a trace loss or inverse comparison
is part of the hypotheses. -/
theorem paired_deficit_of_geometry (hn : 1 ≤ n)
    (hk : Model.body K) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hi : InjOn p (interior K)) (hp : AEMeasurable p (volume.restrict K)) (hH : Measurable H)
    (hdφ : ∀ᵐ x ∂volume.restrict K, HessianAt φ (H (p x)) (p x))
    (hpush : (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E)
    (hleft : ∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x)
    (hg : ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ p x ∧
      ∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v)
    (hb : AEMeasurable b (volume.restrict K))
    (hgeom : ∀ᵐ x ∂volume.restrict K,
      (fderiv ℝ p x).toLinearMap.IsSymmetric ∧ 0 < b x ∧
      Lower (fderiv ℝ p x).toLinearMap (fderiv ℝ (normal ∘ p) x).toLinearMap (b x) ∧
      traceDiv (normal ∘ p) x - b x ≤ f x)
    (hd : IntegrableOn (traceDiv (normal ∘ p)) K volume)
    (hm : (∫ x in K, traceDiv (normal ∘ p) x) = (Model.perimeter K).toReal)
    (hw : IntegrableOn (fun x =>
      forwardWork (normal ∘ p) f 0 x ((H (p x)).comp (fderiv ℝ p x)) - pairing (normal ∘ p) id f 0 x) K volume)
    (hforward : (∫ x in K, forwardWork (normal ∘ p) f 0 x ((H (p x)).comp (fderiv ℝ p x)) -
      pairing (normal ∘ p) id f 0 x) ≤ ∫ x in K, inner ℝ (gradient g x) (gradient φ (p x) - x)) :
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
    0 ≤ reducedInverseDeficit K E p ψ H U b ∧
    reducedInverseDeficit K E p ψ H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  have hJ := unbounded_paired_jacobian hk he.1 hi hp hg hdφ hU hpush hleft
  refine paired_deficit_static hn he hv hφ hU hp hH hdφ hpush hleft
    (hJ.mono fun _ hx => hx.1) hb ?_ hd hm hw hforward
  filter_upwards [hJ,hg,hdφ,hgeom] with x hj hx hd' hm'
  exact exact_applied_of_pair hx.1 hm'.1 hx.2 hd' hj.1 hj.2 hm'.2.1 hm'.2.2.1 hm'.2.2.2

end Crossing.Contact
end
