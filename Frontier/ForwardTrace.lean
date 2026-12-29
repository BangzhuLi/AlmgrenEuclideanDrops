module

public import Frontier.FatouBound
public import Frontier.SmoothGauss
public import Frontier.ForwardTest
public import Frontier.Slopes
public import Frontier.Symmetry
public import Frontier.AEDiff

@[expose] public section

/-! Forward transport: bounded boundary data control the integrated trace.
The Lipschitz constants are allowed to diverge along the approximations. -/

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis Crossing.Jacobian Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {N : X → X}

/-- Chain rule for a smooth target gradient composed with source coordinates.
Only the source differential is required to be symmetric. -/
theorem traceDiv_grad_comp_nonneg {p : X → X} {ψ : X → ℝ} {x : X} {Q G : X →L[ℝ] X}
    (hp : HasFDerivAt p G x) (hq : HasFDerivAt (gradient ψ) Q (p x))
    (hs : G.toLinearMap.IsSymmetric) (hg : ∀ v, 0 ≤ inner ℝ (G v) v)
    (ht : ∀ v, 0 ≤ inner ℝ (Q v) v) :
    0 ≤ traceDiv (gradient ψ ∘ p) x := by
  rw [traceDiv, (hq.comp x hp).fderiv]
  exact trace_test_nonneg Q.toLinearMap G.toLinearMap ht hs hg

/-- Supporting inequalities suffice to supply all sign conditions.
No invertibility of either differential is required. -/
theorem traceDiv_grad_comp_nonneg_of_support {p : X → X} {ψ f : X → ℝ} {x : X}
    (hc : Convex ℝ K) (hx : x ∈ interior K)
    (hs : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (p y) (z - y) ≤ f z)
    (ht : ∀ y z, ψ y + inner ℝ (gradient ψ y) (z - y) ≤ ψ z)
    (hp : ContinuousOn p K) (hd : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ (gradient ψ) (p x)) :
    0 ≤ traceDiv (gradient ψ ∘ p) x := by
  have hy := hd.hasFDerivAt.hasFDerivWithinAt (s := K)
  apply traceDiv_grad_comp_nonneg hd.hasFDerivAt hq.hasFDerivAt
  · exact symmetric_support_derivative hc ⟨x,hx⟩
      (fun _ hz => gradient_of_support_field hs hp hz) (interior_subset hx) hy
  · exact slope_deriv_nonneg hs hx hy
  · exact slope_deriv_nonneg (K := Set.univ) (f := ψ) (fun y _ z _ => ht y z)
      (by simp) hq.hasFDerivAt.hasFDerivWithinAt

variable [MeasurableSpace X] {μ σ : Measure X} {R : ℝ}

omit [FiniteDimensional ℝ X] in
/-- Single-test estimate using the normal trace. Only the values on the
supporting boundary enter the bound. -/
theorem forward_trace_bound {V : X → X} (hG : GaussLaw K N μ σ)
    (hn : ∀ x ∈ skin K, ‖N x‖ = 1) (hσ : σ (skin K) < ∞)
    (hl : ∃ L : ℝ≥0, LipschitzOnWith L V K) (hr : ∀ x ∈ skin K, ‖V x‖ ≤ R) :
    (∫ x in K, traceDiv V x ∂μ) ≤ R * σ.real (skin K) := by
  rw [(hG V hl).2.2]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hσ
  intro x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hn x hx, one_mul]; exact hr x hx)

/-- Nonnegative divergence permits Fatou even with no common derivative
bound. The limiting matrix field itself need not be integrable. -/
theorem forward_trace_limit {Y : ℕ → X → X} {M : X → X →L[ℝ] X}
    (hG : GaussLaw K N μ σ) (hn : ∀ x ∈ skin K, ‖N x‖ = 1)
    (hσ : σ (skin K) < ∞) (hl : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L (Y j) K)
    (hr : ∀ j x, x ∈ K → ‖Y j x‖ ≤ R)
    (hpos : ∀ j, ∀ᵐ x ∂μ.restrict K, 0 ≤ traceDiv (Y j) x)
    (hd : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j => fderiv ℝ (Y j) x) atTop (𝓝 (M x))) :
    (∀ j, (∫ x in K, traceDiv (Y j) x ∂μ) ≤ R * σ.real (skin K)) ∧
    IntegrableOn (fun x => LinearMap.trace ℝ X (M x).toLinearMap) K μ ∧
    (∀ᵐ x ∂μ.restrict K, 0 ≤ LinearMap.trace ℝ X (M x).toLinearMap) ∧
    (∫ x in K, LinearMap.trace ℝ X (M x).toLinearMap ∂μ) ≤ R * σ.real (skin K) := by
  have hb (j : ℕ) : (∫ x in K, traceDiv (Y j) x ∂μ) ≤ R * σ.real (skin K) := by
    apply forward_trace_bound hG hn hσ (hl j)
    rintro x ⟨n,hx⟩
    exact hr j x hx.1
  refine ⟨hb, integral_limit_le_of_nonneg (fun j => (hG _ (hl j)).1) hpos hb ?_⟩
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  filter_upwards [hd] with x hx
  exact (T.continuous.tendsto _).comp hx

/-- Application to smooth target gradients and a Lipschitz source supported
on the body. Only convergence of the target derivatives along the source is
needed. The spatial chain rule supplies the limit product in the order HG. -/
theorem forward_trace_of_support [BorelSpace X] [μ.IsAddHaarMeasure]
    {ψ : ℕ → X → ℝ} {p : X → X} {f : X → ℝ} {L : ℝ≥0} {H : X → X →L[ℝ] X}
    (hk : IsCompact K) (hc : Convex ℝ K) (hG : GaussLaw K N μ σ)
    (hn : ∀ x ∈ skin K, ‖N x‖ = 1) (hσ : σ (skin K) < ∞)
    (hp : LipschitzOnWith L p K)
    (hs : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (p y) (z - y) ≤ f z)
    (ht : ∀ j y z, ψ j y + inner ℝ (gradient (ψ j) y) (z - y) ≤ ψ j z)
    (hq : ∀ j, ContDiff ℝ 1 (gradient (ψ j)))
    (hr : ∀ j x, x ∈ K → ‖gradient (ψ j) (p x)‖ ≤ R)
    (hd : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j => fderiv ℝ (gradient (ψ j)) (p x)) atTop (𝓝 (H (p x)))) :
    let tr := fun x => LinearMap.trace ℝ X ((H (p x)).toLinearMap *
      (fderiv ℝ p x).toLinearMap)
    (∀ j, (∫ x in K, traceDiv (gradient (ψ j) ∘ p) x ∂μ) ≤ R * σ.real (skin K)) ∧
    IntegrableOn tr K μ ∧ (∀ᵐ x ∂μ.restrict K, 0 ≤ tr x) ∧
    (∫ x in K, tr x ∂μ) ≤ R * σ.real (skin K) := by
  let Y := fun j => gradient (ψ j) ∘ p
  let M := fun x => (H (p x)).comp (fderiv ℝ p x)
  have hl (j) : ∃ B : ℝ≥0, LipschitzOnWith B (Y j) K := by
    obtain ⟨C,hC⟩ := (hq j).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (hk.image_of_continuousOn hp.continuousOn)
    exact ⟨C * L, hC.comp hp (mapsTo_image p K)⟩
  have hx := ae_diff_of_null_frontier hk.measurableSet (hc.addHaar_frontier μ) hp
  have hdq (j) := (hq j).differentiable one_ne_zero
  refine forward_trace_limit (Y := Y) (M := M) hG hn hσ hl hr ?_ ?_
  · intro j
    have hnull : ∀ᵐ x ∂μ, x ∉ frontier K := by
      rw [ae_iff]
      simpa using hc.addHaar_frontier μ
    filter_upwards [hx, ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hnull]
      with x hpx hK hfr
    have hi : x ∈ interior K := by
      by_contra h
      exact hfr ⟨subset_closure hK,h⟩
    exact traceDiv_grad_comp_nonneg_of_support hc hi hs (ht j) hp.continuousOn hpx (hdq j _)
  · filter_upwards [hd,hx] with x hdx hpx
    have hcont : Continuous (fun T : X →L[ℝ] X => T.comp (fderiv ℝ p x)) :=
      continuous_id.clm_comp continuous_const
    refine ((hcont.tendsto _).comp hdx).congr' ?_
    exact Eventually.of_forall fun j => (fderiv_comp x (hdq j (p x)) hpx).symm

end Crossing.Contact
end
