module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! A local, coordinate-free sign criterion. No spectral theorem is needed. -/
open Set
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- It is enough to have a separating functional for each nonzero vector.
For M = H G take the covector associated to G v, since G is positive definite
and H is positive semidefinite. No invertibility of H is needed. -/
theorem det_nonneg_of_dual_test (A : X →L[ℝ] X)
    (h : ∀ v : X, v ≠ 0 → ∃ l : X →ₗ[ℝ] ℝ, 0 < l v ∧ 0 ≤ l (A v)) :
    0 ≤ A.det := by
  let I := ContinuousLinearMap.id ℝ X
  let P : ℝ → X →L[ℝ] X := fun t => (1 - t) • I + t • A
  have hc : Continuous P :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hdet : Continuous (fun t => (P t).det) :=
    ContinuousLinearMap.continuous_det.comp hc
  have hi : I.det = 1 := by
    change LinearMap.det (LinearMap.id : X →ₗ[ℝ] X) = 1
    exact LinearMap.det_id
  have h₀ : (P 0).det = 1 := by simpa [P] using hi
  have h₁ : (P 1).det = A.det := by simp [P]
  by_contra! ha
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
    hdet.continuousOn (show (0 : ℝ) ∈ Icc (P 1).det (P 0).det from
      ⟨h₁.trans_le ha.le, h₀.symm ▸ zero_le_one⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact ha.ne (h₁.symm.trans hz))
  change LinearMap.det (P t : X →ₗ[ℝ] X) = 0 at hz
  have hn := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker (P t : X →ₗ[ℝ] X)).ne_bot_iff.mp hn
  obtain ⟨l, hl, hl'⟩ := h v hv0
  have he : (1 - t) • v + t • A v = 0 := LinearMap.mem_ker.mp hv
  have he' := congrArg l he
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at he'
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hl)
    (mul_nonneg ht.1 hl')).ne' he'

end Crossing.Jacobian

