import Frontier.PairedInverse

/-! Static part of Paper I (exact) with no regularization parameter.
The forward test, the contact estimate and the paired Jacobian are
upstream inputs. The inverse perimeter and trace inequalities are derived. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K E : Set (Model.X n)} {φ ψ f g b : Model.X n → ℝ}
    {p Y Z : Model.X n → Model.X n} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The inverse shortfall plus the actual weighted inverse trace, with
the canonical adjugate representative when the determinant equals one. -/
def reducedInverseDeficit (K E : Set (Model.X n)) (p : Model.X n → Model.X n)
    (ψ : Model.X n → ℝ) (H U : Model.X n → Model.X n →L[ℝ] Model.X n)
    (b : Model.X n → ℝ) : ℝ :=
  inverseLoss E ψ U + ∫ x in K, weightedInverseTrace p H b x

theorem paired_deficit_static (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hp : AEMeasurable p (volume.restrict K)) (hH : Measurable H)
    (hdφ : ∀ᵐ x ∂volume.restrict K, HessianAt φ (H (p x)) (p x))
    (hpush : (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E)
    (hleft : ∀ᵐ x ∂volume.restrict K, gradient ψ (gradient φ (p x)) = p x)
    (hdet : ∀ᵐ x ∂volume.restrict K, ((H (p x)).comp (fderiv ℝ p x)).det = 1)
    (hb : AEMeasurable b (volume.restrict K))
    (ha : ∀ᵐ x ∂volume.restrict K,
      Applied (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap
        (U (gradient φ (p x))).toLinearMap (fderiv ℝ Z x).toLinearMap
        (fderiv ℝ normal (p x)).toLinearMap (b x) (f x) 0)
    (hd : IntegrableOn (traceDiv Z) K volume)
    (hm : (∫ x in K, traceDiv Z x) = (Model.perimeter K).toReal)
    (hw : IntegrableOn (fun x =>
      forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) - pairing Z id f 0 x) K volume)
    (hforward : (∫ x in K, forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) -
      pairing Z id f 0 x) ≤ ∫ x in K, inner ℝ (gradient g x) (gradient φ (p x) - x)) :
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
    0 ≤ reducedInverseDeficit K E p ψ H U b ∧
    reducedInverseDeficit K E p ψ H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  have hy : AEMeasurable (gradient φ ∘ p) (volume.restrict K) :=
    (gradient_measurable φ).comp_aemeasurable hp
  have hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y := by
    rw [← hpush]
    apply (ae_map_iff hy ?_).mpr
    · filter_upwards [hleft,hdφ] with x hx hd
      simp only [Function.comp_apply,hx,hd.1,true_and]
    · exact (measurableSet_of_differentiableAt ℝ φ).preimage (gradient_measurable ψ) |>.inter
        (measurableSet_eq_fun ((gradient_measurable φ).comp (gradient_measurable ψ)) measurable_id)
  obtain ⟨hiE,_,hpos⟩ := paired_inverse_perimeter hn he hv hφ hpair hU
  let i := fun x => inverseCost (p x) (U (gradient φ (p x)))
  let w := fun x => forwardWork Z f 0 x ((H (p x)).comp (fderiv ℝ p x)) - pairing Z id f 0 x
  let r := fun y => inverseCost (gradient ψ y) (U y)
  have hi' : Integrable r ((volume.restrict K).map (gradient φ ∘ p)) := by
    rw [hpush]
    exact hiE
  have heq : r ∘ (gradient φ ∘ p) =ᵐ[volume.restrict K] i := by
    filter_upwards [hleft] with x hx
    simp only [i,r,Function.comp_apply,hx]
  have hi : IntegrableOn i K volume := ((integrable_map_measure hi'.1 hy).mp hi').congr heq
  have heq' : (∫ x in K, i x) = ∫ y in E, r y := by
    refine (integral_congr_ae heq.symm).trans ((integral_map hy hi'.1).symm.trans ?_)
    rw [hpush]
  let J := fun x => i x + w x - traceDiv Z x
  have hJ : IntegrableOn J K volume := (hi.add hw).sub hd
  have hctrl : ∀ᵐ x ∂volume.restrict K,
      0 ≤ weightedInverseTrace p H b x ∧ weightedInverseTrace p H b x ≤ J x := by
    filter_upwards [ha,hdet] with x hx hx'
    obtain ⟨N,_,hmn,_,hn,hle⟩ := stress_cancel_excess hx
    unfold weightedInverseTrace
    rw [adjTrace_eq_inverse hx' hmn]
    simp only [Model.X,finrank_euclideanSpace_fin] at hn hle
    exact ⟨hn,hle⟩
  have hD : AEMeasurable (fun x => (H (p x)).comp (fderiv ℝ p x)) (volume.restrict K) := by
    have hcomp : Continuous (fun z : (Model.X n →L[ℝ] Model.X n) ×
        (Model.X n →L[ℝ] Model.X n) => z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp.measurable.comp_aemeasurable
      ((hH.comp_aemeasurable hp).prodMk (measurable_fderiv ℝ p).aemeasurable)
  have hmeas : AEMeasurable (weightedInverseTrace p H b) (volume.restrict K) :=
    hb.mul (((continuous_adjTrace _).measurable.comp_aemeasurable hD).sub aemeasurable_const)
  have ht : IntegrableOn (weightedInverseTrace p H b) K volume :=
    hJ.mono_nonneg hmeas.aestronglyMeasurable (hctrl.mono fun _ hx => hx.1)
      (hctrl.mono fun _ hx => hx.2)
  have hnon : 0 ≤ (∫ x in K, weightedInverseTrace p H b x) :=
    integral_nonneg_of_ae (hctrl.mono fun _ hx => hx.1)
  refine ⟨ht,hpos,hnon,add_nonneg hpos hnon,?_⟩
  have hj := integral_mono_ae ht hJ (hctrl.mono fun _ hx => hx.2)
  have hsplit : (∫ x in K, J x) =
      (∫ y in E, r y) + (∫ x in K, w x) - (Model.perimeter K).toReal := by
    unfold J
    have hsub := integral_sub (hi.add hw) hd
    have hadd := integral_add hi hw
    simp only [Pi.add_apply] at hsub hadd
    rw [hsub,hadd,heq',hm]
  change (Model.perimeter E).toReal - (∫ y in E, r y) +
    (∫ x in K, weightedInverseTrace p H b x) ≤ (Model.perimeter E).toReal -
      (Model.perimeter K).toReal + ∫ x in K, inner ℝ (gradient g x) (gradient φ (p x) - x)
  unfold w at hsplit
  linarith only [hj,hsplit,hforward]

end Crossing.Contact
end
