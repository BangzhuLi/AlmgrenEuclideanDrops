module

public import Frontier.GaussStress
public import Frontier.MollSequence
public import Frontier.StressProduct

@[expose] public section

/-! Passage from the smooth divergence formula to fields that are only
Lipschitz on the body. The normal need only be continuous on the skin. -/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {σ : Measure X} {K : Set X} {N : X → X}

/-- The divergence identity tested only against globally twice continuously
differentiable vector fields. -/
def SmoothGaussLaw (K : Set X) (N : X → X) (μ σ : Measure X) : Prop :=
  ∀ V : X → X, ContDiff ℝ 2 V →
    (∫ x in K, traceDiv V x ∂μ) = ∫ y in skin K, inner ℝ (N y) (V y) ∂σ

omit [FiniteDimensional ℝ X] in
private theorem flux_limit_on_compact {S : Set X} {V : X → X} {Y : ℕ → X → X} {e : ℕ → ℝ}
    (hs : IsCompact S) (hσ : σ S < ∞) (hN : ContinuousOn N S) (hV : ContinuousOn V S)
    (hY : ∀ n, ContinuousOn (Y n) S) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ n x, x ∈ S → dist (Y n x) (V x) ≤ e n) :
    IntegrableOn (fun x => inner ℝ (N x) (V x)) S σ ∧
    Tendsto (fun n => ∫ x in S, inner ℝ (N x) (Y n x) ∂σ) atTop
      (𝓝 (∫ x in S, inner ℝ (N x) (V x) ∂σ)) := by
  have hI (W : X → X) (hw : ContinuousOn W S) :
      IntegrableOn (fun x => inner ℝ (N x) (W x)) S σ := by
    have hF : ContinuousOn (fun x => inner ℝ (N x) (W x)) S := hN.inner hw
    obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hF
    have hc : IntegrableOn (fun _ => D) S σ := integrableOn_const hσ.ne
    exact hc.mono' (hF.aestronglyMeasurable hs.measurableSet)
      ((ae_restrict_mem hs.measurableSet).mono fun x hx => hD x hx)
  refine ⟨hI V hV, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hN
  have hlim : Tendsto (fun n => M * e n * σ.real S) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (he.const_mul M).mul_const (σ.real S)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [dist_eq_norm, ← integral_sub (hI _ (hY n)) (hI V hV)]
  apply norm_setIntegral_le_of_norm_le_const hσ
  intro x hx
  rw [← inner_sub_right, Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  have hx' := hu n x hx
  rw [dist_eq_norm] at hx'
  exact mul_le_mul (hM x hx) hx' (norm_nonneg _) ((norm_nonneg _).trans (hM x hx))

/-- Surface convergence only uses the normal restricted to the supporting
boundary, independently of any choice of extension. -/
theorem gauss_of_smooth_on (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : ContinuousOn N (skin K)) (hσ : σ (skin K) < ∞) (hG : SmoothGaussLaw K N μ σ) :
    GaussLaw K N μ σ := by
  rintro V ⟨L,hL⟩
  obtain ⟨Y,e,B,he,hC,hB,hu,hd⟩ :=
    smooth_lip_sequence hk.measurableSet (hc.addHaar_frontier μ) hL
  have hs : IsCompact (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact hk.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hk.isClosed.closure_subset)
  have hsub : skin K ⊆ K := by
    rintro y ⟨n,hn⟩
    exact hn.1
  obtain ⟨hIf,hf⟩ := flux_limit_on_compact hs hσ hN (hL.continuousOn.mono hsub)
    (fun n => (hC n).continuous.continuousOn) he (fun n x hx => hu n x (hsub hx))
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hb (n : ℕ) : ∀ᵐ x ∂μ.restrict K,
      fderiv ℝ (Y n) x ∈ Metric.closedBall (0 : X →L[ℝ] X) (B : ℝ) := by
    refine Eventually.of_forall fun x => ?_
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hB n)
  have hlim : IntegrableOn (traceDiv V) K μ ∧
      Tendsto (fun n => ∫ x in K, traceDiv (Y n) x ∂μ) atTop
        (𝓝 (∫ x in K, traceDiv V x ∂μ)) :=
    compact_observable_limit hk (isCompact_closedBall _ _) T.continuous
      (fun n => measurable_fderiv ℝ (Y n)) hb hd
  exact ⟨hlim.1, hIf, tendsto_nhds_unique hlim.2
    (hf.congr' (Eventually.of_forall fun n => (hG _ (hC n)).symm))⟩

theorem gauss_of_smooth (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : Continuous N) (hσ : σ (skin K) < ∞) (hG : SmoothGaussLaw K N μ σ) :
    GaussLaw K N μ σ :=
  gauss_of_smooth_on hk hc hi hN.continuousOn hσ hG

end Crossing.Contact
end
