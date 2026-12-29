module

public import Frontier.BoundaryAtlas

@[expose] public section

/-! Contraction of the stress with the outer normal. The ambient normal
derivatives of the fields need not be determined by the boundary data. -/

open Set Filter
open scoped Topology

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {N Z : X → X} {β f : X → ℝ}
    {D T : X →L[ℝ] X} {y b : X}

/-- Differentiate both the unit norm and the scalar-normal product along
a single boundary arc. The normal field is only differentiated on the skin. -/
theorem normal_product_along_arc {v : X} (harc : Arc K N y v)
    (hD : HasFDerivWithinAt N D (skin K) y) (hT : HasFDerivWithinAt Z T (skin K) y)
    (hb : HasGradientWithinAt β b (skin K) y)
    (hZ : ∀ z ∈ skin K, Z z = β z • N z) :
    inner ℝ (N y) (D v) = 0 ∧ T v = β y • D v + inner ℝ b v • N y := by
  obtain ⟨c,d,a,hc,hd,_,he⟩ := harc
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ skin K :=
    he.mono fun t ht => ⟨N (c t),ht.1⟩
  have ht : HasDerivAt c v 0 := by
    rw [← hd]
    exact he.self_of_nhds.2
  have hn := hD.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  have hz := hT.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  have hβ : HasDerivAt (β ∘ c) (inner ℝ b v) 0 :=
    hb.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  constructor
  · have heq : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0]
        fun t => inner ℝ ((N ∘ c) t) ((N ∘ c) t) := by
      filter_upwards [he] with t h
      rw [Function.comp_apply, real_inner_self_eq_norm_sq, h.1.2.1, one_pow]
    have h := ((hn.inner ℝ hn).congr_of_eventuallyEq heq).unique
      (hasDerivAt_const (0:ℝ) (1:ℝ))
    simp only [Function.comp_apply, hc, real_inner_comm (N y) (D v)] at h
    linarith only [h]
  · have heq : Z ∘ c =ᶠ[𝓝 0] (β ∘ c) • (N ∘ c) :=
      hs.mono fun t h => hZ (c t) h
    simpa only [Function.comp_apply, hc] using
      hz.unique ((hβ.smul hn).congr_of_eventuallyEq heq)

/-- The tangential trace of the scalar-normal product sees only the value
of the scalar. The rank-one term pairs a tangent vector with the normal. -/
theorem trace_scaled_normal {n : X} {r : ℝ} (hn : ‖n‖ = 1)
    (hprod : ∀ v, inner ℝ n v = 0 → T v = r • D v + inner ℝ b v • n) :
    LinearMap.trace ℝ X (T.toLinearMap * P n) =
      r * LinearMap.trace ℝ X (D.toLinearMap * P n) := by
  have hmap : T.toLinearMap * P n = r • (D.toLinearMap * P n) +
      (innerSL ℝ (P n b)).toLinearMap.smulRight n := by
    apply LinearMap.ext
    intro ξ
    change T (P n ξ) = r • D (P n ξ) + inner ℝ (P n b) ξ • n
    rw [P_symm n b ξ]
    exact hprod _ (P_tangent hn ξ)
  rw [hmap, map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight]
  change _ + inner ℝ (P n b) n = _
  rw [real_inner_comm, P_tangent hn, add_zero]

/-- Boundary flux cancellation for arbitrary choices of relative derivatives.
No value of the derivative in the normal direction survives. -/
theorem boundary_flux (hy : Outer K y (N y))
    (harc : ∀ v, inner ℝ (N y) v = 0 → Arc K N y v)
    (hD : HasFDerivWithinAt N D (skin K) y)
    (htr : LinearMap.trace ℝ X (D.toLinearMap * P (N y)) = f y)
    (hT : HasFDerivWithinAt Z T (skin K) y)
    (hb : HasGradientWithinAt β b (skin K) y)
    (hZ : ∀ z ∈ skin K, Z z = β z • N z) (a : ℝ) (ξ : X) :
    inner ℝ (N y) (T ξ) + (f y - LinearMap.trace ℝ X T.toLinearMap + a) * inner ℝ (N y) ξ =
    inner ℝ (P (N y) b) ξ + ((1 - β y) * f y + a) * inner ℝ (N y) ξ := by
  have hv (v : X) (ht : inner ℝ (N y) v = 0) :=
    normal_product_along_arc (harc v ht) hD hT hb hZ
  have ht := trace_scaled_normal (D := D) (T := T) (b := b) (r := β y)
    hy.2.1 (fun v h => (hv v h).2)
  rw [htr, trace_P] at ht
  obtain ⟨horth,hprod⟩ := hv _ (P_tangent hy.2.1 ξ)
  have hpair : inner ℝ (N y) (T (P (N y) ξ)) = inner ℝ (P (N y) b) ξ := by
    rw [hprod, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      horth, real_inner_self_eq_norm_sq, hy.2.1, P_symm (N y) b ξ]
    ring
  rw [P_apply, map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hpair
  change LinearMap.trace ℝ X T.toLinearMap - inner ℝ (N y) (T (N y)) = β y * f y at ht
  rw [← hpair, show LinearMap.trace ℝ X T.toLinearMap =
      β y * f y + inner ℝ (N y) (T (N y)) from sub_eq_iff_eq_add.mp ht]
  ring

end Crossing.Contact

