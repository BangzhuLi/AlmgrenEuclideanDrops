module

public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

/-! A bounded continuous correlation score for compactly supported transport. -/
open scoped NNReal
namespace Crossing.OT

/-- Clip the pairing globally without changing it on the product of the
two prescribed closed balls. Neither radius has to be strictly positive. -/
theorem exists_score {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (C R : ℝ≥0) :
    ∃ f : X × X → ℝ, Continuous f ∧ (∃ M : ℝ, ∀ z, ‖f z‖ ≤ M) ∧
      ∀ x y : X, ‖x‖ ≤ C → ‖y‖ ≤ R → f (x, y) = inner ℝ y x := by
  let M : ℝ := (C : ℝ) * (R : ℝ)
  have hM : 0 ≤ M := mul_nonneg C.coe_nonneg R.coe_nonneg
  let f (z : X × X) := min M (max (-M) (inner ℝ z.2 z.1))
  refine ⟨f, ?_, ⟨M, ?_⟩, ?_⟩
  · exact continuous_const.min (continuous_const.max (continuous_snd.inner continuous_fst))
  · intro z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min (neg_le_self hM) (le_max_left _ _), min_le_left _ _⟩
  · intro x y hx hy
    have h : |inner ℝ y x| ≤ M := calc
      _ ≤ ‖y‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ * ‖y‖ := mul_comm _ _
      _ ≤ M := mul_le_mul hx hy (norm_nonneg _) C.coe_nonneg
    change min M (max (-M) (inner ℝ y x)) = inner ℝ y x
    rw [max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]

end Crossing.OT
