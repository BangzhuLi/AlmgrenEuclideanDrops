module

public import Frontier.RoofTransport
public import Frontier.MetricGeometry
public import Frontier.Pointwise
public import Frontier.Bridge

@[expose] public section

/-! The trace calculation for the very same two optimal graphs and
Alexandrov fields as in the change of variables theorem. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Jacobian
open Crossing.OT Crossing.Alex Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {K E : Set X} {δ : ℝ} {F : X → ℝ} {u : X → X} {L R : ℝ≥0}

/-- The metric, spectral data, inverse representation, stress positivity
and cancellation in R22 §§4–5. There is no spectral or derivative input.
For the actual shift, the upper bound on the trace of DZ is still required. -/
theorem regularized_comparison
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hδ : 0 < δ) (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith L u K) :
    ∃ (C : ℝ≥0) (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X),
      let p := slope F u δ
      let ν := (μ.restrict K).map p
      let σ := μ.restrict E
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      ∀ᵐ x ∂μ.restrict K,
        let G := (fderiv ℝ p x).toLinearMap
        let Hx := (H (p x)).toLinearMap
        let Ux := (U (gradient Φ (p x))).toLinearMap
        let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
        let D := (fderiv ℝ normal (p x)).toLinearMap
        let b := (height F δ x * W (p x))⁻¹
        SpectralPair G Hx Ux ∧ Pointwise G Hx Ux Lx D b := by
  obtain ⟨C, φ, Φ, ψ, H, U, _, _, hg, hsym, hfor, hback, h⟩ :=
    regularized_transport hk hc hint he hR hmass hδ hm hF hu
  let p := slope F u δ
  obtain ⟨_, hs, hp, _, _, _, _, _, _, hl⟩ := coordinate_bounds hk hδ hm hF hu
  have hmeas : AEMeasurable p (μ.restrict K) :=
    hl.continuousOn.aemeasurable hk.measurableSet
  have hfr : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier μ
  have hess : ∀ᵐ x ∂μ.restrict K, HessianAt Φ (H (p x)) (p x) :=
    ae_of_ae_map hmeas (h.hessian.2.filter_mono h.source.ae_le)
  refine ⟨C, φ, Φ, ψ, H, U, hfor, hback, h, hg, ?_⟩
  filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hfr,
    hu.ae_differentiableWithinAt (μ := μ) hk.measurableSet,
    h.slope, hsym, hess, h.identities] with x hx hnf hdu hdp hsg hH hid
  have hi : x ∈ interior K := by
    by_contra he'
    exact hnf ⟨subset_closure hx, he'⟩
  have hn := mem_interior_iff_mem_nhds.mp hi
  let G := (fderiv ℝ p x).toLinearMap
  let Hx := (H (p x)).toLinearMap
  let Ux := (U (gradient Φ (p x))).toLinearMap
  have inv : Ux * (Hx * G) = G :=
    congrArg ContinuousLinearMap.toLinearMap hid.2.2
  have sp : SpectralPair G Hx Ux :=
    spectral_pair hsg hdp.2 hH.2.2.2.1 hH.2.2.1 hid.2.1 inv
  obtain ⟨hb, _, hL, hlower, hD⟩ := metric_of_coordinate hi hF hp
    (hδ.trans_le (hs x hx)) (hg x hi) (hdp.1.hasFDerivAt hn).differentiableAt
    (hdu.differentiableAt hn)
  refine ⟨sp, pointwise_of_spectral sp ?_ ?_ hlower hb⟩
  · rw [← hD]
    intro v w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, bend_symm (p x) v w]
  · rw [← hD, smul_mul_assoc]
    exact hL.symm

end Crossing.Jacobian

