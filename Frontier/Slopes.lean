module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A support-plane criterion for the source coordinates of §§4–5.
Here ε denotes a lower bound on the strong convexity modulus and need not
equal the regularization parameter inside the square root of §4. -/
open Set Filter
open scoped Topology
noncomputable section

namespace Crossing.Jacobian

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {f : X → ℝ} {z : X → X} {ε : ℝ} {x : X} {A : X →L[ℝ] X}

/-- Supporting slopes, defined only on K, are monotone there. -/
theorem slope_monotone
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (z x) (y - x) ≤ f y)
    {y : X} (hx : x ∈ K) (hy : y ∈ K) : 0 ≤ inner ℝ (z x - z y) (x - y) := by
  have hxy := hs x hx y hy
  rw [← neg_sub x y, inner_neg_right] at hxy
  rw [inner_sub_left]
  linarith only [hxy, hs y hy x hx]

/-- Adding a positive multiple of the identity gives a uniform lower
Lipschitz estimate even if the domain is not open. -/
theorem slope_antilipschitz
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (z x) (y - x) ≤ f y)
    (hε : 0 < ε) :
    AntilipschitzWith (Real.toNNReal ε⁻¹) (fun x : K => z x + ε • (x : X)) := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  change dist x y ≤ (Real.toNNReal ε⁻¹ : ℝ) * dist (z x + ε • x) (z y + ε • y)
  rw [Real.coe_toNNReal _ (inv_pos.mpr hε).le, le_inv_mul_iff₀ hε, dist_eq_norm,
    dist_eq_norm, add_sub_add_comm, ← smul_sub]
  by_cases h : x = y
  · simp [h]
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  apply (mul_le_mul_iff_left₀ hxy).mp
  calc
    ε * ‖x - y‖ * ‖x - y‖ ≤ inner ℝ ((z x - z y) + ε • (x - y)) (x - y) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, mul_assoc]
      exact le_add_of_nonneg_left (slope_monotone hs hx hy)
    _ ≤ _ := real_inner_le_norm _ _

/-- Relative differentiation of the slope after adding the quadratic term. -/
theorem slope_deriv (hz : HasFDerivWithinAt z A K x) (ε : ℝ) :
    HasFDerivWithinAt (fun y => z y + ε • y) (A + ε • ContinuousLinearMap.id ℝ X) K x := by
  exact hz.add ((hasFDerivWithinAt_id (𝕜 := ℝ) x K).const_smul ε)

/-- At an interior point one-sided directional quotients test the derivative
in every direction. The derivative is only assumed at this point. -/
theorem slope_deriv_nonneg
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (z x) (y - x) ≤ f y)
    (hx : x ∈ interior K) (hz : HasFDerivWithinAt z A K x) (v : X) :
    0 ≤ inner ℝ (A v) v := by
  let a : ℝ → X := fun t => x + t • v
  have ha : HasDerivAt a v 0 := by
    simpa only [one_smul, a] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hm : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hd : HasDerivAt (z ∘ a) (A v) 0 :=
    (hz.hasFDerivAt hm).comp_hasDerivAt_of_eq 0 ha (by simp [a])
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (z (a t) - z x)) (𝓝[>] 0) (𝓝 (A v)) := by
    simpa only [Function.comp_apply, zero_add, show a 0 = x by simp [a]]
      using hd.tendsto_slope_zero_right
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ K := by
    apply ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [show a 0 = x by simp [a]] using hm
  refine ge_of_tendsto (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))) ?_
  filter_upwards [hn, self_mem_nhdsWithin] with t ht' htpos
  have ht0 : 0 < t := htpos
  have h := slope_monotone hs ht' (interior_subset hx)
  rw [show a t - x = t • v by simp [a], real_inner_smul_right] at h
  rw [real_inner_smul_left]
  exact mul_nonneg (inv_pos.mpr ht0).le (nonneg_of_mul_nonneg_right h ht0)

/-- The differential has a strictly positive quadratic form. -/
theorem slope_deriv_pos
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (z x) (y - x) ≤ f y)
    (hε : 0 < ε) (hx : x ∈ interior K) (hz : HasFDerivWithinAt z A K x) :
    ∀ v : X, v ≠ 0 → 0 < inner ℝ ((A + ε • ContinuousLinearMap.id ℝ X) v) v := by
  intro v hv
  change 0 < inner ℝ (A v + ε • v) v
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact add_pos_of_nonneg_of_pos (slope_deriv_nonneg hs hx hz v)
    (mul_pos hε (pow_pos (norm_pos_iff.mpr hv) 2))

end Crossing.Jacobian
