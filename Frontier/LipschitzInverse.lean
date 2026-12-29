module

public import Frontier.Slopes
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open Set Filter Asymptotics
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S : Set X} {p T : X → X} {x : X} {c : ℝ} {L : ℝ≥0} {G D : X →L[ℝ] X}


/-- Strong monotonicity gives inverse Lipschitz control without a forward Lipschitz
assumption or topological assumptions on the source. -/
theorem strong_monotone_antilipschitz (hc : 0 < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ inner ℝ (p x - p y) (x - y)) :
    AntilipschitzWith (Real.toNNReal c⁻¹) (fun x : S => p x) := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  change dist x y ≤ (Real.toNNReal c⁻¹ : ℝ) * dist (p x) (p y)
  rw [Real.coe_toNNReal _ (inv_pos.mpr hc).le, le_inv_mul_iff₀ hc, dist_eq_norm, dist_eq_norm]
  by_cases he : x = y
  · simp [he]
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply (mul_le_mul_iff_left₀ hxy).mp
  rw [mul_assoc, ← sq]
  exact (hp x hx y hy).trans (real_inner_le_norm _ _)

/-- Extend the genuine inverse on the image to the ambient space. -/
theorem exists_lipschitz_left_inverse [FiniteDimensional ℝ X]
    (ha : AntilipschitzWith L (fun x : S => p x)) :
    ∃ T : X → X, LipschitzWith (lipschitzExtensionConstant X * L) T ∧ LeftInvOn T p S := by
  have hi : InjOn p S := by
    intro x hx y hy he
    have hxy : (⟨x, hx⟩ : S) = ⟨y, hy⟩ := ha.injective he
    exact congrArg Subtype.val hxy
  have hr := hi.leftInvOn_invFunOn
  have hL : LipschitzOnWith L (Function.invFunOn p S) (p '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hr hx, hr hy]
    exact ha ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨T,hT,he⟩ := hL.extend_finite_dimension
  exact ⟨T,hT,fun x hx => (he (mem_image_of_mem p hx)).symm.trans (hr hx)⟩

theorem exists_strong_monotone_inverse [FiniteDimensional ℝ X] (hc : 0 < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ inner ℝ (p x - p y) (x - y)) :
    ∃ T : X → X, LipschitzWith (lipschitzExtensionConstant X * Real.toNNReal c⁻¹) T ∧
      LeftInvOn T p S :=
  exists_lipschitz_left_inverse (strong_monotone_antilipschitz hc hp)


/-- Existing graph-support data suffice for the regularized slope. -/
theorem exists_supported_slope_inverse [FiniteDimensional ℝ X] {f : X → ℝ}
    (hc : 0 < c) (hs : ∀ x ∈ S, ∀ y ∈ S, f x + inner ℝ (p x) (y - x) ≤ f y) :
    ∃ T : X → X, LipschitzWith (lipschitzExtensionConstant X * Real.toNNReal c⁻¹) T ∧
      LeftInvOn T (fun x => p x + c • x) S :=
  exists_lipschitz_left_inverse (p := fun x => p x + c • x)
    (Crossing.Jacobian.slope_antilipschitz hs hc)

/-- Lift every small ambient increment `h` to `x + D h`.  The inverse need only be
a left inverse on the source.  In particular no openness of its image or
neighbourhood of differentiability is assumed. -/
theorem lipschitz_inverse_hasFDerivAt (hT : LipschitzWith L T) (hinv : LeftInvOn T p S)
    (hx : x ∈ interior S) (hp : HasFDerivAt p G x) (hGD : ∀ h, G (D h) = h) :
    HasFDerivAt T D (p x) := by
  have hD0 : Tendsto D (𝓝 0) (𝓝 0) := D.continuous.tendsto' _ _ (map_zero D)
  have hi : ∀ᶠ h in 𝓝 (0 : X), x + D h ∈ S := by
    have ht : Tendsto (fun h => x + D h) (𝓝 (0 : X)) (𝓝 x) := by
      simpa only [add_zero] using hD0.const_add x
    exact ht (mem_interior_iff_mem_nhds.mp hx)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hp ⊢
  have haux : (fun h => p (x + D h) - p x - G (D h)) =o[𝓝 (0 : X)] fun h => h :=
    (hp.comp_tendsto hD0).trans_isBigO (D.isBigO_id _)
  refine IsBigO.trans_isLittleO ?_ haux
  apply IsBigO.of_bound (L : ℝ)
  filter_upwards [hi] with h hh
  rw [hinv (interior_subset hx), hGD,
    show T (p x + h) - x - D h = -(x + D h - T (p x + h)) by abel, norm_neg,
    show p (x + D h) - p x - h = p (x + D h) - (p x + h) by abel]
  have hu := hT.norm_sub_le (p (x + D h)) (p x + h)
  rw [hinv hh] at hu
  exact hu

theorem lipschitz_inverse_hasFDerivAt_of_unit [FiniteDimensional ℝ X]
    (hT : LipschitzWith L T) (hinv : LeftInvOn T p S)
    (hx : x ∈ interior S) (hp : HasFDerivAt p G x) (hu : IsUnit G.toLinearMap) :
    HasFDerivAt T (LinearMap.toContinuousLinearMap (Ring.inverse G.toLinearMap)) (p x) := by
  apply lipschitz_inverse_hasFDerivAt hT hinv hx hp
  intro v
  exact LinearMap.congr_fun (Ring.mul_inverse_cancel G.toLinearMap hu) v

theorem lipschitz_inverse_hasFDerivAt_of_pos [FiniteDimensional ℝ X]
    (hT : LipschitzWith L T) (hinv : LeftInvOn T p S)
    (hx : x ∈ interior S) (hp : HasFDerivAt p G x)
    (hg : ∀ v, v ≠ 0 → 0 < inner ℝ (G v) v) :
    HasFDerivAt T (LinearMap.toContinuousLinearMap (Ring.inverse G.toLinearMap)) (p x) := by
  apply lipschitz_inverse_hasFDerivAt_of_unit hT hinv hx hp
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra h
  have hu := hg v h
  change G v = 0 at hv
  simp [hv] at hu

/-- The derivative inherits the inverse Lipschitz bound on the image, which
is in general sharper than the global extension bound. -/
theorem derivative_lower_of_antilipschitz
    (ha : AntilipschitzWith L (fun x : S => p x))
    (hx : x ∈ interior S) (hp : HasFDerivAt p G x) (v : X) :
    ‖v‖ ≤ (L : ℝ) * ‖G v‖ := by
  let a := fun t : ℝ => x + t • v
  have had : HasDerivAt a v 0 := by
    simpa only [one_smul, a] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (p ∘ a) (G v) 0 :=
    hp.comp_hasDerivAt_of_eq 0 had (by simp [a])
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (p (a t) - p x)) (𝓝[>] 0) (𝓝 (G v)) := by
    simpa only [Function.comp_apply, zero_add, show a 0 = x by simp [a]]
      using hd.tendsto_slope_zero_right
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ S := by
    apply had.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [show a 0 = x by simp [a]] using mem_interior_iff_mem_nhds.mp hx
  refine ge_of_tendsto (ht.norm.const_mul (L : ℝ)) ?_
  filter_upwards [hn, self_mem_nhdsWithin] with t ht' htpos
  have ht0 : 0 < t := htpos
  have h := ha.le_mul_dist (⟨a t,ht'⟩ : S) ⟨x,interior_subset hx⟩
  change dist (a t) x ≤ (L : ℝ) * dist (p (a t)) (p x) at h
  rw [dist_eq_norm, dist_eq_norm, show a t - x = t • v by simp [a], norm_smul,
    Real.norm_of_nonneg ht0.le] at h
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le, mul_left_comm,
    le_inv_mul_iff₀ ht0]
  exact h

/-- A relative source derivative at an interior point already suffices.
The bound on the derivative of *any* Lipschitz extension is independent of
the cost of extending off the image.  No positivity hypothesis is needed. -/
theorem inverse_derivative_on_image [FiniteDimensional ℝ X] {B : ℝ≥0}
    (ha : AntilipschitzWith L (fun x : S => p x))
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p S)
    (hx : x ∈ interior S) (hp : HasFDerivWithinAt p G S x) :
    DifferentiableAt ℝ T (p x) ∧
    (fderiv ℝ T (p x)).toLinearMap * G.toLinearMap = 1 ∧
    G.toLinearMap * (fderiv ℝ T (p x)).toLinearMap = 1 ∧
    ‖fderiv ℝ T (p x)‖ ≤ (L : ℝ) := by
  have hp' := hp.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx)
  have hl := derivative_lower_of_antilipschitz ha hx hp'
  have hu : IsUnit G.toLinearMap := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change G v = 0 at hv
    simpa [hv] using hl v
  have hder := lipschitz_inverse_hasFDerivAt_of_unit hT hinv hx hp' hu
  have hG : G.toLinearMap * (fderiv ℝ T (p x)).toLinearMap = 1 := by
    rw [hder.fderiv]
    exact Ring.mul_inverse_cancel G.toLinearMap hu
  refine ⟨hder.differentiableAt, ?_, hG, ?_⟩
  · rw [hder.fderiv]
    exact Ring.inverse_mul_cancel G.toLinearMap hu
  · apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
    intro v
    have hv : G (fderiv ℝ T (p x) v) = v := LinearMap.congr_fun hG v
    simpa only [hv] using hl (fderiv ℝ T (p x) v)

end Crossing.Contact
end
