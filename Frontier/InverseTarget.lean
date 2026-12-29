module

public import Frontier.InversePullback
public import Frontier.RoofTransport
public import Frontier.Envelope

@[expose] public section

/-! Pull the source inverse and the weighted defect back to the physical target.
All derivative assertions for the target displacement are relative to the
differentiability set of the backward potential. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT

variable {n : ℕ} {K E : Set (Model.X n)} {p T u : Model.X n → Model.X n}
    {φ Φ ψ β J F : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {L B C R M : ℝ≥0} {δ : ℝ}

theorem inverse_target_push
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hk : IsCompact K) (hp : ContinuousOn p K)
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p K) :
    (volume.restrict E).map (T ∘ gradient ψ) = volume.restrict K ∧
    ∀ᵐ y ∂volume.restrict E, gradient ψ y = p (T (gradient ψ y)) := by
  have hm := hp.aemeasurable (μ := volume) hk.measurableSet
  have he : T ∘ p =ᵐ[volume.restrict K] id :=
    (ae_restrict_mem hk.measurableSet).mono fun x hx => hinv hx
  have hg := gradient_measurable ψ
  constructor
  · rw [← Measure.map_map hT.continuous.measurable hg, ht.backward_push,
      AEMeasurable.map_map_of_aemeasurable hT.continuous.measurable.aemeasurable hm,
      Measure.map_congr he, Measure.map_id]
  · have ha : ∀ᵐ t ∂(volume.restrict E).map (gradient ψ), t ∈ p '' K := by
      rw [ht.backward_push]
      apply (ae_map_iff hm (hk.image_of_continuousOn hp).measurableSet).mpr
      exact (ae_restrict_mem hk.measurableSet).mono (fun x hx => mem_image_of_mem p hx)
    filter_upwards [ae_of_ae_map hg.aemeasurable ha] with y hy
    obtain ⟨x,hx,hxy⟩ := hy
    rw [← hxy, hinv hx]

theorem TransportDefect.target_integral
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hk : IsCompact K) (hp : ContinuousOn p K)
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p K) :
    IntegrableOn (fun y => J (T (gradient ψ y))) E volume ∧
    (∫ y in E, J (T (gradient ψ y))) = ∫ x in K, J x := by
  have hmap := (inverse_target_push ht hk hp hT hinv).1
  have hm := (hT.continuous.measurable.comp (gradient_measurable ψ)).aemeasurable
    (μ := volume.restrict E)
  have hi : Integrable J ((volume.restrict E).map (T ∘ gradient ψ)) := by
    rw [hmap]
    exact hd.integrable
  refine ⟨(integrable_map_measure hi.1 hm).mp hi, ?_⟩
  exact ((integral_map hm hi.1).symm.trans (by rw [hmap]))

/-- Transfer the displacement estimate to target-a.e. points. The arbitrary
scale parameter and both potentials are unchanged. -/
theorem TransportDefect.target_derivative
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hk : IsCompact K) (hc : Convex ℝ K) (hp : ContinuousOn p K)
    (hsym : ∀ᵐ x ∂volume.restrict K, (fderiv ℝ p x).toLinearMap.IsSymmetric)
    (ha : AntilipschitzWith L (fun x : K => p x))
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p K) :
    ∀ᵐ y ∂volume.restrict E,
      let x := T (gradient ψ y)
      x ∈ interior K ∧ gradient ψ y = p x ∧ gradient Φ (p x) = y ∧ 0 ≤ J x ∧
      (0 < β x → ∃ D : Model.X n →L[ℝ] Model.X n,
        HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
          {z | DifferentiableAt ℝ ψ z} y ∧
        ∀ v, ‖D v‖ ≤ 4 * Real.sqrt ((L : ℝ) * (J x / β x) * inner ℝ (U y v) v) +
          2 * Real.sqrt (J x / β x) * ‖v‖) := by
  have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier volume
  have hess : ∀ᵐ x ∂volume.restrict K, HessianAt Φ (H (p x)) (p x) :=
    ae_of_ae_map (hp.aemeasurable hk.measurableSet) (ht.hessian.2.filter_mono ht.source.ae_le)
  have hall := (ae_restrict_mem hk.measurableSet).and ((ae_restrict_of_ae hfr).and
    (ht.slope.and (hsym.and (hess.and (ht.identities.and (hd.nonneg.and hd.controls))))))
  obtain ⟨hmap,heq⟩ := inverse_target_push ht hk hp hT hinv
  rw [← hmap] at hall
  have hm := (hT.continuous.measurable.comp (gradient_measurable ψ)).aemeasurable
    (μ := volume.restrict E)
  filter_upwards [ae_of_ae_map hm hall, heq, ht.right, ae_restrict_of_ae ht.inverse_hessian.2]
    with y hy he hr hU
  intro x
  obtain ⟨hx,hn,hp',hsg,hH,hid,hj,hdef⟩ := hy
  have hi : x ∈ interior K := by
    by_contra h
    exact hn ⟨subset_closure hx, h⟩
  have hfy : gradient Φ (p x) = y := by rw [show p x = gradient ψ y from he.symm, hr]
  refine ⟨hi,he,hfy,hj,?_⟩
  intro hb
  let G := (fderiv ℝ p x).toLinearMap
  let Hx := (H (p x)).toLinearMap
  let Ux := (U (gradient Φ (p x))).toLinearMap
  have inv : Ux * (Hx * G) = G :=
    congrArg ContinuousLinearMap.toLinearMap hid.2.2
  have sp : SpectralPair G Hx Ux :=
    spectral_pair hsg hp'.2 hH.2.2.2.1 hH.2.2.1 hid.2.1 inv
  change InverseExcess G Hx (U (gradient Φ (p x))).toLinearMap (β x) (J x) at hdef
  unfold Ux at sp
  rw [hfy] at hdef sp
  exact hdef.displacement_derivative sp hb ha hT hinv hi hp'.1 he hU.2.1

/-- For a regularized roof any uniform height bound gives one common
extension constant for the whole family. No upper bound on the forward
Lipschitz constants appears in the derivative estimate. -/
theorem regularized_target_inverse
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (hδ : 0 < δ) (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith M u K) (hL : 0 < L) (hbound : ∀ x ∈ K, height F δ x ≤ L)
    (ht : TransportConclusion volume K E (slope F u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope F u δ) Φ ψ H U
      (fun x => (height F δ x * W (slope F u δ x))⁻¹) J) :
    let p := slope F u δ
    let β := fun x => (height F δ x * W (p x))⁻¹
    ∃ T : Model.X n → Model.X n, LipschitzWith (lipschitzExtensionConstant (Model.X n) * L) T ∧
      LeftInvOn T p K ∧ (volume.restrict E).map (T ∘ gradient ψ) = volume.restrict K ∧
      IntegrableOn (fun y => J (T (gradient ψ y))) E volume ∧
      (∫ y in E, J (T (gradient ψ y))) = (∫ x in K, J x) ∧
      ∀ᵐ y ∂volume.restrict E,
        let x := T (gradient ψ y)
        x ∈ interior K ∧ gradient ψ y = p x ∧ gradient Φ (p x) = y ∧ 0 ≤ J x ∧
        0 < β x ∧ ∃ D : Model.X n →L[ℝ] Model.X n,
          HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
            {z | DifferentiableAt ℝ ψ z} y ∧
          ∀ v, ‖D v‖ ≤ 4 * Real.sqrt ((L : ℝ) * (J x / β x) * inner ℝ (U y v) v) +
            2 * Real.sqrt (J x / β x) * ‖v‖ := by
  intro p β
  obtain ⟨hsq,hs,hp,_,_,_,_,_,_,hl⟩ := coordinate_bounds hk hδ hm hF hu
  have hs0 : ∀ x ∈ K, 0 < height F δ x := fun x hx => hδ.trans_le (hs x hx)
  have hL' : 0 < (L : ℝ) := hL
  have hb : ∀ x ∈ K, (L : ℝ)⁻¹ * height F δ x ≤ 1 := by
    intro x hx
    rw [inv_mul_le_iff₀ hL', mul_one]
    exact hbound x hx
  have ha : AntilipschitzWith L (fun x : K => p x) := by
    simpa only [inv_inv, Real.toNNReal_coe, sub_add_cancel] using
      slope_antilipschitz (f := fun x => -height F δ x - (L : ℝ)⁻¹ / 2 * ‖x‖ ^ 2)
        (z := fun x => p x - (L : ℝ)⁻¹ • x) (roof_support hF hsq hs0 hb hp)
        (inv_pos.mpr hL')
  obtain ⟨T,hT,hinv⟩ := exists_lipschitz_left_inverse ha
  obtain ⟨hi,he⟩ := hd.target_integral ht hk hl.continuousOn hT hinv
  have hsym : ∀ᵐ x ∂volume.restrict K, (fderiv ℝ p x).toLinearMap.IsSymmetric := by
    have hg := gradient_neg_height hF hsq hs0 hp hl.continuousOn
    filter_upwards [ae_restrict_mem hk.measurableSet, ht.slope] with x hx hx'
    exact symmetric_support_derivative hc hint hg hx hx'.1
  refine ⟨T,hT,hinv,(inverse_target_push ht hk hl.continuousOn hT hinv).1,hi,he,?_⟩
  filter_upwards [hd.target_derivative ht hk hc hl.continuousOn hsym ha hT hinv] with y hy
  intro x
  obtain ⟨hx,hq,hy',hj,hder⟩ := hy
  have hβ : 0 < β x := inv_pos.mpr (mul_pos (hs0 x (interior_subset hx)) (W_pos _))
  exact ⟨hx,hq,hy',hj,hβ,hder hβ⟩

/-- The required upper bound for all envelopes in a fixed ball and all
positive regularization scales at most one. -/
theorem envelope_height_le (hk : IsCompact K) (hc : Convex ℝ K) {r : ℝ}
    (hr : K ⊆ Metric.closedBall 0 r) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ x ∈ K, height (envelope K) δ x ≤ r + 1 := by
  intro x hx
  have hnorm (z : Model.X n) (hz : z ∈ K) : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall] using hr hz
  have hr0 := (norm_nonneg _).trans (hnorm x hx)
  have hlow : -(r^2) / 2 ≤ envelope K x := by
    apply envelope_greatest hk (convexOn_const (-(r^2) / 2) hc) _ hx
    intro z hz
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) 2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  linarith only [hlow, pow_le_pow_left₀ hδ.le hδ' 2, sq_nonneg ‖x‖, hr0]

end Crossing.Contact
end
