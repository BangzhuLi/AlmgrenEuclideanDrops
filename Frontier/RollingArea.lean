module

public import Frontier.FluxNormalization
public import Frontier.SignedMean

@[expose] public section

/-! Normalized Hausdorff area computes variational perimeter and
Lipschitz flux for every rolling convex body. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

open MeasureTheory.Measure

/-- The same positive constant works in every tangent plane and for every
test field. It is chosen before K and is not assumed to be one. -/
theorem rolling_area_formula (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Set (Model.X n)) (r : ℝ), Model.body K →
      0 < r → InnerSpheres K r →
      let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
      let σ := Real.toNNReal c • μ
      let N := gradient (signedSupport K)
      IsFiniteMeasure σ ∧ 0 < σ (frontier K) ∧ GaussLaw K N volume σ ∧
      Model.perimeter K = ENNReal.ofReal c * hausdorffMeasure ((n-1:ℕ):ℝ) (frontier K) ∧
      (∀ W : Model.X n → Model.X n, (∃ L : ℝ≥0, LipschitzOnWith L W K) →
        (∫ x in K, traceDiv W x) = c * ∫ y, inner ℝ (N y) (W y) ∂μ) ∧
      ∀ᵐ x ∂σ, DifferentiableAt ℝ N x ∧ Outer K x (N x) ∧
        LinearMap.trace ℝ (Model.X n) ((fderiv ℝ N x).toLinearMap * P (N x)) = signedMean K x ∧
        Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (signedMean K x)) := by
  obtain ⟨c,hc,huni⟩ := signed_flux_unique_area hn
  refine ⟨c,hc,?_⟩
  intro K r hk hr hs μ σ N
  obtain ⟨τ,hfin,hsub,hpos,_,hg,hper,_⟩ := signed_flux_measure hn hk hr hs
  have he : τ = σ := huni K r hk hr hs τ hfin hsub hg
  subst τ
  refine ⟨hfin,hpos,hg,?_,?_,?_⟩
  · rw [hper]
    unfold σ μ
    rw [Measure.smul_apply,Measure.restrict_apply isClosed_frontier.measurableSet,inter_self]
    rfl
  · intro W hl
    rw [(hg W hl).2.2,skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    unfold σ μ
    rw [Measure.restrict_smul,Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_self,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
      Real.coe_toNNReal _ hc.le]
  · exact ae_smul_measure ((signedTrace_ae hn hk hr hs).mono fun _ hx =>
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.2⟩) _

/-- No prior smoothness, normal-field data, or variation identities
are needed at a minimizer among convex bodies. -/
theorem convex_min_area_formula (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : Model.X n → ℝ) (v : ℝ) (K : Set (Model.X n)),
      0 < v → Model.potential g → Model.convexMin g v K →
      let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
      let N := gradient (signedSupport K)
      Model.perimeter K = ENNReal.ofReal c * hausdorffMeasure ((n-1:ℕ):ℝ) (frontier K) ∧
      ∀ W : Model.X n → Model.X n, (∃ L : ℝ≥0, LipschitzOnWith L W K) →
        (∫ x in K, traceDiv W x) = c * ∫ y, inner ℝ (N y) (W y) ∂μ := by
  obtain ⟨c,hc,h⟩ := rolling_area_formula hn
  refine ⟨c,hc,?_⟩
  intro g v K hv hg hm μ N
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  obtain ⟨_,_,_,hP,hG,_⟩ := h K r hm.1 hr hs
  exact ⟨hP,hG⟩

end Crossing.Contact
end
