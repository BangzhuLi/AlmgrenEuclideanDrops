module

public import Frontier.IntegratedStress
public import Frontier.GraphCoupling

@[expose] public section

/-! Fixed scale comparison with two retained defects. The weight of the
inverse trace is prescribed pointwise. A nonnegative integrable function
dominates that weighted trace without requiring a measurable choice of
matrix inverses. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A pointwise inverse, with a bound on its excess trace. -/
def InverseExcess (G H U : Module.End ℝ X) (b J : ℝ) : Prop :=
  ∃ A : Module.End ℝ X, A * (H * G) = 1 ∧ (H * G) * A = 1 ∧ G * A = U ∧
    0 ≤ b * (LinearMap.trace ℝ X A - Module.finrank ℝ X) ∧
    b * (LinearMap.trace ℝ X A - Module.finrank ℝ X) ≤ J

omit [FiniteDimensional ℝ X] in
theorem stress_cancel_excess {x : X} {Z : X → X} {f : X → ℝ} {s b : ℝ} {z : X}
    {H U G : X →L[ℝ] X}
    (ha : Applied G.toLinearMap H.toLinearMap U.toLinearMap (fderiv ℝ Z x).toLinearMap
      (fderiv ℝ normal z).toLinearMap b (f x) s) :
    InverseExcess G.toLinearMap H.toLinearMap U.toLinearMap b
      (inverseCost z U + (forwardWork Z f s x (H.comp G) - pairing Z id f s x) -
        traceDiv Z x) := by
  obtain ⟨_,⟨N,h₁,h₂,h₃,hdu,ht⟩,_⟩ := ha
  refine ⟨N,h₁,h₂,h₃,ht.inverse,?_⟩
  have h := (le_add_of_nonneg_right ht.forward).trans ht.combined
  simp only [MetricOT.loss,mul_sub,mul_one,map_sub,← hdu] at h
  unfold inverseCost forwardWork pairing
  rw [fderiv_id]
  change _ ≤ _ + (LinearMap.trace ℝ X
    (stressTensor Z f s x * (H.toLinearMap * G.toLinearMap)) -
      LinearMap.trace ℝ X (stressTensor Z f s x * 1)) - _
  rw [mul_one]
  unfold stressTensor traceDiv
  linarith only [h]

variable {n : ℕ} {K E : Set (Model.X n)} {p Z : Model.X n → Model.X n}
    {f g φ Φ ψ β : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {L C R : ℝ≥0} {A B T a s : ℝ}

def inverseLoss (E : Set (Model.X n)) (ψ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) : ℝ :=
  (Model.perimeter E).toReal - ∫ y in E, inverseCost (gradient ψ y) (U y)

/-- The inverse loss is taken on the actual target, with its original
marginal. The nonnegative integral on the source controls the inverse trace. -/
structure TransportDefect (K E : Set (Model.X n)) (p : Model.X n → Model.X n)
    (Φ ψ : Model.X n → ℝ) (H U : Model.X n → Model.X n →L[ℝ] Model.X n)
    (β J : Model.X n → ℝ) : Prop where
  inverse_integrable : IntegrableOn (fun y => inverseCost (gradient ψ y) (U y)) E volume
  inverse_nonneg : 0 ≤ inverseLoss E ψ U
  integrable : IntegrableOn J K volume
  nonneg : ∀ᵐ x ∂volume.restrict K, 0 ≤ J x
  controls : ∀ᵐ x ∂volume.restrict K,
    InverseExcess (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap
      (U (gradient Φ (p x))).toLinearMap (β x) (J x)

/-- Version of fixed_transport_bound preserving both inverse deficits.
The same transport pair and the same scale enter every conclusion. -/
theorem fixed_transport_defect
    (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContDiff ℝ 2 g)
    (hkB : ∀ x ∈ K, ‖x‖ ≤ T)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (ha : ∀ᵐ x ∂volume.restrict K,
      Applied (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap
        (U (gradient Φ (p x))).toLinearMap (fderiv ℝ Z x).toLinearMap
        (fderiv ℝ normal (p x)).toLinearMap (β x) (f x) s)
    (hd : IntegrableOn (traceDiv Z) K volume)
    (hm : |(∫ x in K, traceDiv Z x) - (Model.perimeter K).toReal| ≤ a)
    (hstress : ∀ (ξ : Model.X n → Model.X n) (Q : ℝ) (J : ℝ≥0),
      LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
      IntegrableOn (pairing Z ξ f s) K volume ∧
      |(∫ x in K, pairing Z ξ f s x) - ∫ x in K, inner ℝ (gradient g x) (ξ x)| ≤
        B * (A * Q)) :
    ∃ (J : Model.X n → ℝ) (π : Measure (Model.X n × Model.X n)),
      TransportDefect K E p Φ ψ H U β J ∧
      Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      (∫ z, Model.linearCost g z ∂π) =
        (∫ x in K, inner ℝ (gradient g x) (gradient Φ (p x) - x)) ∧
      inverseLoss E ψ U + (∫ x in K, J x) ≤
        (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          (∫ z, Model.linearCost g z ∂π) + (a + B * (A * (R + T))) := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence ht.backward.1 ht.backward.2
  obtain ⟨hiE,_,hQ⟩ := inverse_perimeter_limit (p := gradient ψ) (U := U) he hf
    (fun j => smooth_gradient_C1 (hu.1 j).1)
    (fun j => Eventually.of_forall fun y => by
      obtain ⟨hs,hpos⟩ := smooth_gradient_psd (hu.1 j).1 (hu.1 j).2.1 y
      exact ⟨hs,fun v => by rw [real_inner_comm]; exact hpos v⟩)
    (ae_restrict_of_ae (ht.inverse_hessian.2.mono fun y hy => hu.2 y (U y) hy))
  obtain ⟨hi,heq⟩ := inverse_pull hk.measurableSet hp ht hiE
  obtain ⟨hj,hw,he'⟩ := forward_transport_bound hk hc hg hkB hp ht
    (ha.mono fun _ hx => ⟨_,_,_,hx⟩) hstress
  have hid := (hstress id T 1 LipschitzWith.id.lipschitzOnWith hkB).1
  have hy : AEMeasurable (gradient Φ ∘ p) (volume.restrict K) :=
    (gradient_measurable Φ).comp_aemeasurable (hp.continuousOn.aemeasurable hk.measurableSet)
  obtain ⟨π,hπ,hlin,hcost⟩ := coupling_of_push hk hg hy ht.push hj
  let J := fun x => inverseCost (p x) (U (gradient Φ (p x))) +
    (forwardWork Z f s x ((H (p x)).comp (fderiv ℝ p x)) - pairing Z id f s x) - traceDiv Z x
  have hJ : IntegrableOn J K volume := (hi.add (hw.sub hid)).sub hd
  have hJp : ∀ᵐ x ∂volume.restrict K, 0 ≤ J x :=
    ha.mono fun _ hx => sub_nonneg.mpr (stress_cancel hx)
  refine ⟨J,π,⟨hiE,sub_nonneg.mpr hQ,hJ,hJp,
    ha.mono fun _ hx => stress_cancel_excess hx⟩,hπ,hlin,hcost,?_⟩
  unfold inverseLoss J
  have hsub := integral_sub (hi.add (hw.sub hid)) hd
  have hadd := integral_add hi (hw.sub hid)
  simp only [Pi.add_apply,Pi.sub_apply] at hsub hadd
  simp only [Function.comp_apply] at hcost
  rw [hsub,hadd,heq,hcost]
  linarith only [(abs_le.mp hm).1,he']

end Crossing.Contact
end
