module

public import Frontier.StressBoundary
public import Frontier.BoundaryIntegral

@[expose] public section

/-! The divergence theorem remains an independent input. All measures
are explicit. No identification of surface mass with BV perimeter is made. -/
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] {K : Set X} {N Z ξ : X → X} {f β : X → ℝ}
  {δ C D M A Q s : ℝ} {μ σ : Measure X}

/-- Ordinary divergence formula for every Lipschitz field, with the surface
measure on the supporting boundary. No reference to stress or transport. -/
def GaussLaw (K : Set X) (N : X → X) (μ σ : Measure X) : Prop :=
  ∀ V : X → X, (∃ L : ℝ≥0, LipschitzOnWith L V K) →
    IntegrableOn (traceDiv V) K μ ∧ IntegrableOn (fun y => inner ℝ (N y) (V y)) (skin K) σ ∧
    (∫ x in K, traceDiv V x ∂μ) = ∫ y in skin K, inner ℝ (N y) (V y) ∂σ

omit [FiniteDimensional ℝ X] in
theorem trace_mass (hn : NormalData K f N) (ht : TraceControl K N Z β δ C D)
    (hS : MeasurableSet (skin K)) (hσ : σ (skin K) < ∞) (hgauss : GaussLaw K N μ σ)
    (hl : ∃ L : ℝ≥0, LipschitzOnWith L Z K) :
    |(∫ x in K, traceDiv Z x ∂μ) - (σ (skin K)).toReal| ≤
      (σ (skin K)).toReal * (C * δ^2) := by
  obtain ⟨_,hI,hg⟩ := hgauss Z hl
  have he : (fun y => inner ℝ (N y) (Z y)) =ᵐ[σ.restrict (skin K)] β := by
    filter_upwards [ae_restrict_mem hS] with y hy
    rw [ht.1 _ hy,real_inner_smul_right,real_inner_self_eq_norm_sq,(hn.outer hy).2.1,one_pow,mul_one]
  rw [hg,integral_congr_ae he]
  exact boundary_mass_bound hσ ht.2.1 (hI.congr he)

def stressAction (Z ξ : X → X) (f : X → ℝ) (s : ℝ) (x : X) :=
  stressTensor Z f s x (ξ x)

/-- Estimate for a smooth comparison field. The bound is independent of all
derivative norms of the test field and off-boundary derivatives of Z. -/
theorem stress_action_bound (hn : NormalData K f N) (ht : TraceControl K N Z β δ C D)
    (hd : 0 ≤ D) (hS : MeasurableSet (skin K)) (hσ : σ (skin K) < ∞)
    (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hg : ∀ x ∈ skin K, |f x| ≤ M) (hξ : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hz : ∀ x ∈ skin K, DifferentiableAt ℝ Z x)
    (hl : ∃ L : ℝ≥0, LipschitzOnWith L (stressAction Z ξ f s) K) :
    |∫ x in K, traceDiv (stressAction Z ξ f s) x ∂μ| ≤
      (σ (skin K)).toReal * ((D + C*M + A) * δ^2 * Q) := by
  obtain ⟨_,hI,hG⟩ := hgauss _ hl
  obtain ⟨η,hη,he⟩ := flux_from_trace hn ht hd
    (fun x hx => (hz x hx).hasFDerivAt.hasFDerivWithinAt) s
  have heq : (fun y => inner ℝ (N y) (stressAction Z ξ f s y)) =ᵐ[σ.restrict (skin K)]
      fun y => inner ℝ (η y) (ξ y) + ((1-β y)*f y+s)*inner ℝ (N y) (ξ y) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    change inner ℝ (N y) (fderiv ℝ Z y (ξ y) + (f y - traceDiv Z y + s) • ξ y) = _
    rw [inner_add_right,real_inner_smul_right]
    exact he y hy (ξ y)
  rw [hG,integral_congr_ae heq]
  exact boundary_integral_bound hσ hs hη ht.2.1 (fun _ hx => (hn.outer hx).2.1)
    hg hξ (hI.congr heq)

end Crossing.Contact
end
