import Frontier.OriginalMaps

/-! The full paired relative derivatives and the inverse determinant
on the source. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
    {L C : ℝ≥0} {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}


def PairedDerivativeAt (p T : Model.X n → Model.X n) (φ : Model.X n → ℝ)
    (H U : Model.X n → Model.X n →L[ℝ] Model.X n) (x : Model.X n) : Prop :=
  let Y := gradient φ ∘ p
  let X := T ∘ gradient (dualValue φ)
  let G := fderiv ℝ p x
  let D := fderiv ℝ T (p x)
  let M := (H (p x)).comp G
  let N := D.comp (U (Y x))
  DifferentiableAt ℝ φ (p x) ∧ DifferentiableAt ℝ (dualValue φ) (Y x) ∧
  HasFDerivWithinAt Y M {z | DifferentiableAt ℝ φ (p z)} x ∧
  HasFDerivWithinAt X N {y | DifferentiableAt ℝ (dualValue φ) y} (Y x) ∧
  D.toLinearMap = Ring.inverse G.toLinearMap ∧
  N.comp M = ContinuousLinearMap.id ℝ _ ∧ M.det = 1 ∧ N.det = 1

theorem ZeroScalePair.original_derivatives (h : ZeroScalePair K E p φ H U) (hk : Model.body K)
    (hp : AEMeasurable p (volume.restrict K)) (ha : (volume.restrict K).map p ≪ volume)
    (ht : LipschitzWith C T) (hi : LeftInvOn T p (interior K))
    (hg : ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ p x ∧
      ∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v) :
    ∀ᵐ x ∂volume.restrict K, PairedDerivativeAt p T φ H U x := by
  let Y := gradient φ ∘ p
  have hY : AEMeasurable Y (volume.restrict K) :=
    (gradient_measurable φ).comp_aemeasurable hp
  have hU := h.inverse_hessian
  rw [← h.push] at hU
  have hm : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hH := ae_of_ae_map hp (h.forward_hessian.filter_mono ha.ae_le)
  filter_upwards [hm,hg,hH,ae_of_ae_map hY hU,h.jacobians,h.left] with x hx hx' hh hu hj hl
  let G := fderiv ℝ p x
  let D := fderiv ℝ T (p x)
  let M := (H (p x)).comp G
  let N := D.comp (U (Y x))
  have huG : IsUnit G.toLinearMap := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hz := hx'.2 v hn
    change fderiv ℝ p x v = 0 at hv
    simp [hv] at hz
  have hD := lipschitz_inverse_hasFDerivAt_of_unit ht hi
    (show x ∈ interior (interior K) by rwa [interior_interior]) hx'.1.hasFDerivAt huG
  have hD' : D.toLinearMap = Ring.inverse G.toLinearMap := by
    unfold D
    rw [hD.fderiv]
    rfl
  have hNM : N.comp M = ContinuousLinearMap.id ℝ _ := by
    have hNM' : D.toLinearMap * G.toLinearMap = 1 := by
      rw [hD']
      exact Ring.inverse_mul_cancel _ huG
    ext v : 1
    change D (((U (Y x)).comp M) v) = v
    rw [show (U (Y x)).comp M = G from hj.2]
    exact LinearMap.congr_fun hNM' v
  refine ⟨hh.1,hu.1,?_,?_,hD',hNM,hj.1,?_⟩
  · exact hh.2.1.comp x hx'.1.hasFDerivAt.hasFDerivWithinAt (fun z hz => hz)
  · have hdx : HasFDerivAt T D (gradient (dualValue φ) (Y x)) := by
      rw [show gradient (dualValue φ) (Y x) = p x from hl]
      exact hD.differentiableAt.hasFDerivAt
    exact hdx.comp_hasFDerivWithinAt (Y x) hu.2.1
  · have hNM' : LinearMap.det (N.toLinearMap.comp M.toLinearMap) = 1 :=
      (congrArg (fun A => LinearMap.det (ContinuousLinearMap.toLinearMap A)) hNM).trans
        LinearMap.det_id
    have hM : LinearMap.det M.toLinearMap = 1 := hj.1
    rw [LinearMap.det_comp,hM,mul_one] at hNM'
    exact hNM'

end Crossing.Contact
end
