module

public import Frontier.StressLimit

@[expose] public section

/-! A uniform error in the prescribed scalar curvature contributes only
a boundary flux proportional to the norm of the test field. -/
open Set Filter MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} {N Z ξ : X → X} {f g H β : X → ℝ}
    {δ C D M A Q s l ε : ℝ} {L : ℝ≥0}

omit [FiniteDimensional ℝ X] in
/-- The stress field Z is not perturbed. Only the scalar input changes. -/
theorem reciprocal_scalar_bound (hN : ∀ x ∈ skin K, ‖N x‖ = 1)
    (hε : 0 ≤ ε) (herr : ∀ x ∈ skin K, |f x - H x| ≤ ε)
    (hq : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q) (Z : X → X) (s : ℝ) :
    ∀ x ∈ skin K, |inner ℝ (N x) (reciprocalField Z ξ f s x) -
      inner ℝ (N x) (reciprocalField Z ξ H s x)| ≤ ε * Q := by
  intro x hx
  rw [← inner_sub_right,reciprocalField,reciprocalField,add_sub_add_left_eq_sub,
    ← sub_smul,add_sub_add_right_eq_sub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hN x hx,one_mul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (herr x hx) (hq x hx) (norm_nonneg _) hε

private theorem reciprocal_scalar_lip (hk : IsCompact K)
    (hξ : ContDiff ℝ 2 ξ) (hf : ContDiff ℝ 2 f)
    (hz : ∃ L : ℝ≥0, LipschitzOnWith L Z K) (s : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (reciprocalField Z ξ f s) K := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hD : ContDiff ℝ 1 (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  obtain ⟨_,hlξ⟩ := (hξ.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlf⟩ := (hf.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hld⟩ := hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlz⟩ := hz
  exact reciprocalField_lipschitzOnWith s hk hlz hlξ hlf hld

variable [MeasurableSpace X] [BorelSpace X] {μ σ : Measure X} [μ.IsAddHaarMeasure]

/-- The approximate stress identity. H extends the true boundary curvature.
Only the boundary mismatch, not the derivatives of H, affects the error.
The result is uniform over Lipschitz tests bounded on the boundary. -/
theorem approx_stress_integral (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hn : NormalData K H N)
    (hN : ContDiff ℝ 2 N) (ht : TraceControl K N Z β δ C D) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hσ : σ (skin K) < ∞) (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hm : ∀ x ∈ skin K, |H x| ≤ M) (hq : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hξ : LipschitzOnWith L ξ K) (hg : ContDiff ℝ 2 g)
    (hz : ∃ J : ℝ≥0, LipschitzOnWith J Z K)
    (hH : ContDiff ℝ 2 H) (hε : 0 ≤ ε) (herr : ∀ x ∈ skin K, |l - g x - H x| ≤ ε) :
    let f := fun x => l - g x
    IntegrableOn (pairing Z ξ f s) K μ ∧
    |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
      (σ (skin K)).toReal * (((D+C*M+A) * δ^2 + ε) * Q) := by
  intro f
  refine stress_limit hk (hc.addHaar_frontier μ) (fun _ hx => (hn.outer hx).1) hz
    (continuous_const.sub hg.continuous) hg ?_ hξ hq
  intro Y T hY hT
  have hS : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact isClosed_frontier.measurableSet
  have hf : ContDiff ℝ 2 f := contDiff_const.sub hg
  have hb := reciprocal_integral_bound hk hn hN ht hC hD hS hσ hgauss hs hm hT hY hH hz
  have hd := gauss_perturbation hgauss hσ (reciprocal_scalar_lip hk hY hf hz s)
    (reciprocal_scalar_lip hk hY hH hz s)
    (reciprocal_scalar_bound (fun _ hx => (hn.outer hx).2.1) hε herr hT Z s)
  have he := (reciprocal_integral_eq hk hc hg hY hz hgauss s l).2
  rw [← he]
  refine (abs_le.mpr ?_)
  change |(∫ x in K, traceDiv (reciprocalField Z Y f s) x ∂μ) -
    ∫ x in K, traceDiv (reciprocalField Z Y H s) x ∂μ| ≤ _ at hd
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hd).1,(abs_le.mp hd).2]

end Crossing.Contact
end
