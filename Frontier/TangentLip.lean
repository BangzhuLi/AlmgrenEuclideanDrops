module

public import Frontier.BoundaryAtlas

@[expose] public section

/-! Tangential control of a scalar field along the supporting boundary. -/

open Set Filter
open scoped Topology

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {N Z : X → X} {β : X → ℝ}
    {D T : X →L[ℝ] X} {y n b : X}

/-- Only the tangent component of a relative gradient is bounded.
The realizing arcs need not have any common interval of definition. -/
theorem tangent_gradient_bound (hy : Outer K y n)
    (harc : ∀ v, inner ℝ n v = 0 → Arc K N y v)
    (hb : HasGradientWithinAt β b (skin K) y) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ skin K, ∀ z ∈ skin K, |β x - β z| ≤ L * dist x z) :
    ‖P n b‖ ≤ L := by
  obtain ⟨c,d,a,hc,hd,_,he⟩ := harc (P n b) (P_tangent hy.2.1 b)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ skin K :=
    he.mono fun t ht => ⟨N (c t),ht.1⟩
  have ht : HasDerivAt c (P n b) 0 := by
    rw [← hd]
    exact he.self_of_nhds.2
  have hβ : HasDerivAt (β ∘ c) (inner ℝ b (P n b)) 0 :=
    hb.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  have hlim : ‖inner ℝ b (P n b)‖ ≤ L * ‖P n b‖ := by
    refine le_of_tendsto_of_tendsto hβ.tendsto_slope_zero.norm
      (ht.tendsto_slope_zero.norm.const_mul L) ?_
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t h
    simp only [Function.comp_apply, zero_add, norm_smul, Real.norm_eq_abs]
    have hle := hl (c t) h (c 0) hs.self_of_nhds
    rw [dist_eq_norm] at hle
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hinner : ‖P n b‖^2 = inner ℝ b (P n b) := by
    rw [← real_inner_self_eq_norm_sq, P_symm n b (P n b),
      ← Module.End.mul_apply, P_sq hy.2.1]
  rw [← hinner, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq] at hlim
  rcases (norm_nonneg (P n b)).eq_or_lt with h | h
  · exact h.ge.trans hL
  · exact le_of_mul_le_mul_right hlim h

/-- Recover the scalar derivative from a local equality on the skin.
The quotient works as soon as the normal field is nonzero at the base point. -/
theorem gradient_of_scaled_normal (hy : Outer K y (N y))
    (hD : HasFDerivWithinAt N D (skin K) y) (hT : HasFDerivWithinAt Z T (skin K) y)
    (hZ : ∀ᶠ z in 𝓝[skin K] y, Z z = β z • N z) :
    ∃ b : X, HasGradientWithinAt β b (skin K) y := by
  have hnum := hT.inner ℝ hD
  have hden := hD.inner ℝ hD
  have hn : inner ℝ (N y) (N y) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,hy.2.1,one_pow]
    exact one_ne_zero
  have heq : β =ᶠ[𝓝[skin K] y] fun z => inner ℝ (Z z) (N z) * (inner ℝ (N z) (N z))⁻¹ := by
    have hev : ∀ᶠ z in 𝓝[skin K] y, inner ℝ (N z) (N z) ≠ 0 :=
      hden.continuousWithinAt.eventually (isOpen_ne.eventually_mem hn)
    filter_upwards [hZ,hev] with z hz hne
    rw [← div_eq_mul_inv, hz, real_inner_smul_left, mul_div_cancel_right₀ _ hne]
  have hdiff := hnum.differentiableWithinAt.mul (hden.differentiableWithinAt.inv hn)
  have hβ : DifferentiableWithinAt ℝ β (skin K) y :=
    (heq.differentiableWithinAt_iff_of_mem ⟨_,hy⟩).mpr hdiff
  exact ⟨_,hβ.hasGradientWithinAt⟩

end Crossing.Contact

