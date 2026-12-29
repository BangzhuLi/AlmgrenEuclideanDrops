module

public import Frontier.LayerRate

@[expose] public section

/-! Weighted volume first variation for the actual hull. No prior
stationarity or strict curvature is used. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}
variable {D : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}

open scoped Pointwise
open MeasureTheory.Measure
variable {σ : Measure (Model.X n)} {c : ℝ}

theorem normalVariation_weighted_rate (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ) (hf : LocallyLipschitz f) :
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in frontier K, ψ y * f y ∂σ)) := by
  have hl : LocallyLipschitz ψ := by
    simpa using hconc.neg.locallyLipschitz.neg
  let D := K + closedBall (0 : Model.X n) 1
  let R := layerRegion D (signedSupport K) ψ
  obtain ⟨hD,_⟩ := layer_ambient hk
  obtain ⟨M,_,_,hen⟩ := eventually_variation_enclosure hn hk hr hs hψ hconc
  let A := 2*M*M
  have hvol (a : ℝ) : Tendsto (fun t => (volume.real (R a t) - volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in frontier K, ψ y ∂σ)) := by
    simpa only [setIntegral_one_eq_measureReal,mul_one] using
      signed_layer_first_variation hn hk hr hs hg hl (LocallyLipschitz.const (1:ℝ)) a
  refine layer_sandwich hD.1 hf.continuous ?_
    (signed_layer_first_variation hn hk hr hs hg hl hf (-A)) (hvol (-A)) (hvol A)
  have hout := normalVariation_eventually_subset hn hk hr hs hψ.continuousOn
  filter_upwards [hen,hout.filter_mono nhdsWithin_le_nhds] with t he hsub
  have hm := layerRegion_measurable hD.1 (continuous_signedSupport hn hk) hψ
  obtain ⟨hlo,hhi⟩ := he.2.2 A le_rfl
  refine ⟨hm _ _,he.1.1.measurableSet,hm _ _,?_,?_,inter_subset_left⟩
  · rintro x ⟨_,hx⟩
    apply hlo
    change signedSupport K x ≤ t * ψ x + -A * t^2 at hx
    change signedSupport K x - t * ψ x ≤ -(A * t^2)
    linarith only [hx]
  · intro x hx
    refine ⟨hsub hx,?_⟩
    have hb : signedSupport K x - t * ψ x ≤ A * t^2 := hhi hx
    change signedSupport K x ≤ t * ψ x + A * t^2
    linarith only [hb]

/-- A dimension-only area coefficient for all rolling bodies. -/
def areaScale (n : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (K : Set (Model.X n)) (r : ℝ), Model.body K → 0 < r → InnerSpheres K r →
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Model.perimeter K = ENNReal.ofReal c * hausdorffMeasure ((n-1:ℕ):ℝ) (frontier K) ∧
    GaussLaw K (gradient (signedSupport K)) volume (Real.toNNReal c • μ)

theorem exists_areaScale (hn : 1 ≤ n) : ∃ c, areaScale n c := by
  obtain ⟨c,hc,h⟩ := rolling_area_formula hn
  refine ⟨c,hc,?_⟩
  intro K r hk hr hs μ
  obtain ⟨_,_,hg,hp,_⟩ := h K r hk hr hs
  exact ⟨hp,hg⟩

theorem normalVariation_integral (hn : 1 ≤ n) (hc : areaScale n c)
    (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ) (hf : LocallyLipschitz f) :
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ y, ψ y * f y ∂μ)) := by
  intro μ
  have h := normalVariation_weighted_rate hn hk hr hs (hc.2 K r hk hr hs).2 hψ hconc hf
  rw [Measure.restrict_smul,Measure.restrict_restrict isClosed_frontier.measurableSet,
    inter_self,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
    Real.coe_toNNReal _ hc.1.le] at h
  exact h

theorem normalVariation_volume (hn : 1 ≤ n) (hc : areaScale n c)
    (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ) :
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => (volume.real (normalVariation K ψ t) - volume.real K) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ y, ψ y ∂μ)) := by
  simpa only [setIntegral_one_eq_measureReal,mul_one] using
    normalVariation_integral hn hc hk hr hs hψ hconc (LocallyLipschitz.const (1:ℝ))

theorem weighted_hull_variation (hn : 1 ≤ n) :
    ∃ c, areaScale n c ∧ ∀ (K : Set (Model.X n)) (r : ℝ), Model.body K → 0 < r →
    InnerSpheres K r → ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ →
    ∀ f : Model.X n → ℝ, LocallyLipschitz f →
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ y, ψ y * f y ∂μ)) := by
  obtain ⟨c,hc⟩ := exists_areaScale hn
  exact ⟨c,hc,fun _ _ hk hr hs _ hψ hconc _ hf =>
    normalVariation_integral hn hc hk hr hs hψ hconc hf⟩

end Crossing.Contact
end
