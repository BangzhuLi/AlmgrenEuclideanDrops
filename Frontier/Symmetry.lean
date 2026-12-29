module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Linarith
public import Frontier.Roof

@[expose] public section

/-! Differentiating the support field. No continuity of its derivative
and no extension of that field across the boundary are required. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {p u : X → X} {f F s : X → ℝ} {δ : ℝ}

theorem gradient_of_support_field
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (p x) (y - x) ≤ f y)
    (hp : ContinuousOn p K) {x : X} (hx : x ∈ interior K) : HasGradientAt f (p x) x := by
  have hx' := interior_subset hx
  have hK := mem_interior_iff_mem_nhds.mp hx
  have ht : Tendsto (fun y => ‖p y - p x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hp.continuousAt hK).sub (continuousAt_const (y := p x))).norm.tendsto
  rw [hasGradientAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [hK] with y hy
  have h := hs x hx' y hy
  have h' := hs y hy x hx'
  rw [← neg_sub y x, inner_neg_right] at h'
  have hb : ‖f y - f x - inner ℝ (p x) (y - x)‖ ≤ ‖p y - p x‖ * ‖y-x‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [h])]
    refine le_trans ?_ ((le_abs_self _).trans (abs_real_inner_le_norm (p y - p x) (y-x)))
    rw [inner_sub_left]
    linarith only [h']
  by_cases he : y = x
  · subst y
    simp
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg _))).trans_eq
    (by rw [mul_comm ‖p y - p x‖, inv_mul_cancel_left₀ hn])

theorem symmetric_support_derivative (hc : Convex ℝ K) (hne : (interior K).Nonempty)
    (hg : ∀ x ∈ interior K, HasGradientAt f (p x) x)
    {x : X} {G : X →L[ℝ] X} (hx : x ∈ K) (hd : HasFDerivWithinAt p G K x)
    (v w : X) : inner ℝ (G v) w = inner ℝ v (G w) := by
  let d : X →L[ℝ] (X →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap
  have ht : ∀ y ∈ interior K, HasFDerivAt f ((d ∘ p) y) y :=
    fun y hy => (hg y hy).hasFDerivAt
  have hd' : HasFDerivWithinAt (d ∘ p) (d.comp G) (interior K) x :=
    d.hasFDerivAt.comp_hasFDerivWithinAt x (hd.mono interior_subset)
  rw [real_inner_comm (G w) v]
  exact hc.second_derivative_within_at_symmetric hne ht hx hd' v w

theorem gradient_neg_height
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hsq : ∀ x ∈ K, (s x)^2 = -2 * F x - ‖x‖^2 + δ^2)
    (hs : ∀ x ∈ K, 0 < s x) (hp : ∀ x ∈ K, s x • p x = x + u x)
    (hl : ContinuousOn p K) :
    ∀ x ∈ interior K, HasGradientAt (fun y => -s y) (p x) x := by
  have h := roof_support (ε := 0) hF hsq hs (fun _ _ => by simp) hp
  intro x hx
  exact gradient_of_support_field (by simpa using h) hl hx

end Crossing.Jacobian

