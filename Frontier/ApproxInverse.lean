import Frontier.ApproxDefect
import Mathlib.Topology.Instances.Matrix

/-! The inverse excess is a measurable integrand. On the transport pairs,
the determinant is one, so the trace of the adjugate is exactly the trace
of the inverse. Off those pairs the formula gives a continuous observable
of the derivative without any choice of inverses. -/
open Set MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

def adjTrace (D : X →L[ℝ] X) : ℝ :=
  let b := Module.finBasis ℝ X
  (LinearMap.toMatrix b b D.toLinearMap).adjugate.trace

theorem continuous_adjTrace (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : Continuous (adjTrace (X := X)) := by
  let b := Module.finBasis ℝ X
  have h : Continuous (fun D : X →L[ℝ] X => LinearMap.toMatrix b b D.toLinearMap) := by
    refine continuous_matrix ?_
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.continuous.comp
      (continuous_id.clm_apply continuous_const)
  exact h.matrix_adjugate.matrix_trace

theorem adjTrace_eq_inverse {D : X →L[ℝ] X} {Q : Module.End ℝ X}
    (hd : D.det = 1) (hq : D.toLinearMap * Q = 1) :
    adjTrace D = LinearMap.trace ℝ X Q := by
  let b := Module.finBasis ℝ X
  let M := LinearMap.toMatrix b b D.toLinearMap
  let N := LinearMap.toMatrix b b Q
  have hd' : M.det = 1 := (LinearMap.det_toMatrix b _).trans hd
  have hmn : M * N = 1 := by
    unfold M N
    rw [← LinearMap.toMatrix_mul,hq,LinearMap.toMatrix_one]
  have he : M.adjugate = N := calc
    _ = M.adjugate * (M * N) := by rw [hmn,mul_one]
    _ = N := by rw [← mul_assoc,Matrix.adjugate_mul,hd',one_smul,one_mul]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  exact congrArg Matrix.trace he

variable {n : ℕ} {K E : Set (Model.X n)} {p u : Model.X n → Model.X n}
    {φ Φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {L C R : ℝ≥0} {δ : ℝ}

def weightedInverseTrace (p : Model.X n → Model.X n)
    (H : Model.X n → Model.X n →L[ℝ] Model.X n) (β : Model.X n → ℝ) (x : Model.X n) : ℝ :=
  β x * (adjTrace ((H (p x)).comp (fderiv ℝ p x)) - (n : ℝ))

theorem TransportDefect.trace_integral
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hp : AEMeasurable p (volume.restrict K)) (hb : AEMeasurable β (volume.restrict K)) :
    IntegrableOn (weightedInverseTrace p H β) K volume ∧
    (∀ᵐ x ∂volume.restrict K, 0 ≤ weightedInverseTrace p H β x ∧
      weightedInverseTrace p H β x ≤ J x) ∧
    0 ≤ (∫ x in K, weightedInverseTrace p H β x) ∧
    (∫ x in K, weightedInverseTrace p H β x) ≤ ∫ x in K, J x := by
  have hD : AEMeasurable (fun x => (H (p x)).comp (fderiv ℝ p x)) (volume.restrict K) := by
    have hcomp : Continuous (fun z : (Model.X n →L[ℝ] Model.X n) ×
        (Model.X n →L[ℝ] Model.X n) => z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp.measurable.comp_aemeasurable
      ((ht.hessian.1.comp_aemeasurable hp).prodMk (measurable_fderiv ℝ p).aemeasurable)
  have hJ : AEMeasurable (weightedInverseTrace p H β) (volume.restrict K) :=
    hb.mul (((continuous_adjTrace _).measurable.comp_aemeasurable hD).sub aemeasurable_const)
  have h : ∀ᵐ x ∂volume.restrict K, 0 ≤ weightedInverseTrace p H β x ∧
      weightedInverseTrace p H β x ≤ J x := by
    filter_upwards [hd.controls,ht.identities] with x hx hy
    obtain ⟨Q,_,hq,_,hl,hu⟩ := hx
    have he := adjTrace_eq_inverse hy.2.1 hq
    unfold weightedInverseTrace
    rw [he]
    simpa only [Model.X,finrank_euclideanSpace_fin] using And.intro hl hu
  have hi := hd.integrable.mono_nonneg hJ.aestronglyMeasurable (h.mono fun _ hx => hx.1)
    (h.mono fun _ hx => hx.2)
  exact ⟨hi,h,integral_nonneg_of_ae (h.mono fun _ hx => hx.1),
    integral_mono_ae hi hd.integrable (h.mono fun _ hx => hx.2)⟩

/-- The explicit reciprocal radius weight coming from the envelope needs
no additional measurability hypothesis. -/
theorem envelope_weight_ae (hk : IsCompact K) (hδ : 0 < δ)
    (hu : LipschitzOnWith L u K) (hs : Supports (envelope K) u K) :
    let p := slope (envelope K) u δ
    AEMeasurable p (volume.restrict K) ∧
      AEMeasurable (fun x => (height (envelope K) δ x * W (p x))⁻¹) (volume.restrict K) := by
  intro p
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk hδ (envelope_le hk) hs hu
  have hf : ContinuousOn (envelope K) K := fun _ hx =>
    (gradient_within_of_support hs hu.continuousOn hx).hasFDerivWithinAt.continuousWithinAt
  have hh : ContinuousOn (height (envelope K) δ) K :=
    Real.continuous_sqrt.comp_continuousOn
      (((continuousOn_const.mul hf).sub (continuousOn_id.norm.pow 2)).add continuousOn_const)
  have hw : ContinuousOn (fun x => W (p x)) K :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add (hp.continuousOn.norm.pow 2))
  exact ⟨hp.continuousOn.aemeasurable hk.measurableSet,
    ((hh.mul hw).aemeasurable hk.measurableSet).inv⟩

/-- Both integrated losses are controlled, with the actual reciprocal
radius weight, by the fixed-scale deficit term of the comparison. -/
theorem TransportDefect.envelope_losses
    (hk : IsCompact K) (hδ : 0 < δ)
    (hu : LipschitzOnWith L u K) (hs : Supports (envelope K) u K)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J) :
    let p := slope (envelope K) u δ
    let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
    IntegrableOn (weightedInverseTrace p H β) K volume ∧
    0 ≤ inverseLoss E ψ U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H β x) ∧
    inverseLoss E ψ U + (∫ x in K, weightedInverseTrace p H β x) ≤
      inverseLoss E ψ U + ∫ x in K, J x := by
  obtain ⟨hp,hb⟩ := envelope_weight_ae hk hδ hu hs
  obtain ⟨hi,_,hn,hl⟩ := hd.trace_integral ht hp hb
  exact ⟨hi,hd.inverse_nonneg,hn,add_le_add le_rfl hl⟩

end Crossing.Contact
end
