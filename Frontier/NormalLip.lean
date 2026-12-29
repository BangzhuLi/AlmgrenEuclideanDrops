module

public import Frontier.BoundaryAtlas
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The normal map is a contraction, independently of regularization. -/

open Set Crossing.Jacobian
open scoped NNReal

namespace Crossing.Contact

/-- The sharper constant one follows from the differential of the graph normal. -/
theorem normal_nonexpansive (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    LipschitzWith 1 (normal (X := X)) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun v => (normal_deriv v).differentiableAt) ?_
  intro v
  rw [(normal_deriv v).fderiv]
  change ‖(W v)⁻¹ • Crossing.Jacobian.bend v‖ ≤ (1:ℝ)
  have hW : 1 ≤ W v := by nlinarith only [W_pos v, W_sq v, sq_nonneg ‖v‖]
  have hi : ‖(W v)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (W_pos v).le)]
    exact inv_le_one_of_one_le₀ hW
  have hb : ‖Crossing.Jacobian.bend v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul, Crossing.Jacobian.bend_apply]
    have hq : ‖inner ℝ (normal v) u • normal v‖ ≤ |inner ℝ (normal v) u| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_normal_lt_one v).le
    have hsq : ‖inner ℝ (normal v) u • normal v‖^2 ≤ (inner ℝ (normal v) u)^2 :=
      sq_le_sq.mpr (by rwa [abs_norm])
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (normal v) u]
    linarith only [hsq, sq_nonneg (inner ℝ (normal v) u)]
  rw [norm_smul]
  exact (mul_le_mul hi hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem normal_lipschitz (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    LipschitzWith 2 (normal (X := X)) :=
  (normal_nonexpansive X).weaken (by norm_num)

/-- For each positive regularization the normal extension is Lipschitz
on the full closed body. The bound for the slope may depend on δ. -/
theorem extension_lipschitz {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {u : X → X} {L : ℝ≥0} {δ : ℝ}
    (hk : IsCompact K) (hs : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (normal ∘ slope (envelope K) u δ) K := by
  obtain ⟨_,_,_,_,_,D,_,_,_,hd⟩ := coordinate_bounds hk hδ (envelope_le hk) hs hl
  refine ⟨D,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have he := (normal_nonexpansive X).dist_le_mul
    (slope (envelope K) u δ x) (slope (envelope K) u δ y)
  rw [NNReal.coe_one, one_mul] at he
  exact he.trans (hd.dist_le_mul _ hx _ hy)

end Crossing.Contact

