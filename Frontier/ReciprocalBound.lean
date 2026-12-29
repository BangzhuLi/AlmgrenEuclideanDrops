module

public import Frontier.GaussStress
public import Frontier.Reciprocity

@[expose] public section

/-! Pass from smooth lifts of a scalar normal trace to a Lipschitz vector
field by comparing the boundary values of reciprocal fields. -/
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] {K : Set X} {N Z Y ξ : X → X} {f β γ : X → ℝ}
  {δ C D M A Q s : ℝ} {μ σ : Measure X}

omit [FiniteDimensional ℝ X] in
theorem gauss_perturbation (hgauss : GaussLaw K N μ σ) (hσ : σ (skin K) < ∞)
    {V W : X → X} (hv : ∃ c : ℝ≥0, LipschitzOnWith c V K)
    (hw : ∃ c : ℝ≥0, LipschitzOnWith c W K) {E : ℝ}
    (he : ∀ y ∈ skin K, |inner ℝ (N y) (V y) - inner ℝ (N y) (W y)| ≤ E) :
    |(∫ x in K, traceDiv V x ∂μ) - ∫ x in K, traceDiv W x ∂μ| ≤
      E * (σ (skin K)).toReal := by
  obtain ⟨_,h₁,e₁⟩ := hgauss _ hv
  obtain ⟨_,h₂,e₂⟩ := hgauss _ hw
  rw [e₁,e₂,← integral_sub h₁ h₂,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hσ
  intro y hy
  rw [Real.norm_eq_abs]
  exact he y hy

theorem reciprocal_smooth_bound (hn : NormalData K f N) (ht : TraceControl K N Y γ δ C D)
    (hd : 0 ≤ D) (hS : MeasurableSet (skin K)) (hσ : σ (skin K) < ∞)
    (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hg : ∀ x ∈ skin K, |f x| ≤ M) (hξ : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hy : ContDiff ℝ 2 Y) (hξ' : ContDiff ℝ 2 ξ) (hf : Differentiable ℝ f)
    (hl : ∃ L : ℝ≥0, LipschitzOnWith L (stressAction Y ξ f s) K) :
    |∫ x in K, traceDiv (reciprocalField Y ξ f s) x ∂μ| ≤
      (σ (skin K)).toReal * ((D + C*M + A) * δ^2 * Q) := by
  have he : traceDiv (reciprocalField Y ξ f s) =ᵐ[μ.restrict K]
      traceDiv (stressAction Y ξ f s) := by
    apply Eventually.of_forall
    intro x
    exact traceDiv_reciprocal_eq_stress s
      (Eventually.of_forall (hξ'.differentiable (by decide)))
      ((hξ'.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
      (Eventually.of_forall (hy.differentiable (by decide)))
      ((hy.fderiv_right (m := 1) (by decide)).differentiable (by decide) x) (hf x)
  rw [integral_congr_ae he]
  exact stress_action_bound hn ht hd hS hσ hgauss hs hg hξ
    (fun x _ => hy.differentiable (by decide) x) hl

omit [FiniteDimensional ℝ X] in
/-- Boundary errors may include a constant depending on the derivatives of ξ.
This constant disappears after taking the scalar approximation limit. -/
theorem gauss_close (hgauss : GaussLaw K N μ σ) (hσ : σ (skin K) < ∞)
    {V : X → X} (hv : ∃ c : ℝ≥0, LipschitzOnWith c V K)
    {E R : ℝ} (hr : 0 ≤ R)
    (hap : ∀ ε : ℝ, 0 < ε → ∃ W : X → X,
      (∃ c : ℝ≥0, LipschitzOnWith c W K) ∧
      (∀ y ∈ skin K, |inner ℝ (N y) (V y) - inner ℝ (N y) (W y)| ≤ R * ε) ∧
      |∫ x in K, traceDiv W x ∂μ| ≤ E) :
    |∫ x in K, traceDiv V x ∂μ| ≤ E := by
  refine le_of_forall_pos_le_add ?_
  intro t ht
  let r := R * (σ (skin K)).toReal
  have hr' : 0 ≤ r := by unfold r; positivity
  let ε := t/(r+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨W,hw,he,hb⟩ := hap ε hε
  have h := gauss_perturbation hgauss hσ hv hw he
  have hle : R * ε * (σ (skin K)).toReal ≤ t := by
    calc
      _ = ε * r := by dsimp [r]; ring
      _ ≤ ε * (r+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = t := div_mul_cancel₀ _ (by positivity)
  exact (abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2,hle]))

end Crossing.Contact
end
