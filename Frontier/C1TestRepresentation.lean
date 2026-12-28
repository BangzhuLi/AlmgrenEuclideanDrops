import Frontier.PositiveTest
import Frontier.Model
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! C¹ tests majorize continuous compactly supported functions by smooth cutoffs. -/
open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
namespace Crossing.Contact

variable {n : ℕ}

/-- C¹ tests as a submodule of continuous compactly supported maps. -/
def c1TestSpace (n : ℕ) : Submodule ℝ C_c(Model.X n,ℝ) :=
  { carrier := {f | ContDiff ℝ 1 f}
    zero_mem' := by
      change ContDiff ℝ 1 (fun _ : Model.X n => (0 : ℝ))
      exact contDiff_const
    add_mem' := fun {f g} hf hg =>
      (show ContDiff ℝ 1 f from hf).add (show ContDiff ℝ 1 g from hg)
    smul_mem' := fun r f hf =>
      (show ContDiff ℝ 1 f from hf).const_smul r }

set_option maxHeartbeats 1600000 in
/-- Scaled C¹ cutoffs dominate every compactly supported continuous map. -/
theorem c1_test_majorize (y : C_c(Model.X n,ℝ)) :
    ∃ v : c1TestSpace n, 0 ≤ (c1TestSpace n).subtype v + y := by
  have hK : IsCompact (tsupport y) := y.hasCompactSupport
  obtain ⟨U,hU,hKU,_,hc⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ _)
  obtain ⟨φ,hφ,hb,hs,ht⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hU hK.isClosed hKU
  have hcs : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rwa [hs]
  obtain ⟨b,hb'⟩ := hK.exists_bound_of_continuousOn y.continuous.continuousOn
  let f : C_c(Model.X n,ℝ) := ⟨⟨φ,hφ.continuous⟩,hcs⟩
  refine ⟨|b| • (⟨f,hφ⟩ : c1TestSpace n), fun x => ?_⟩
  change 0 ≤ |b| * φ x + y x
  by_cases hx : x ∈ tsupport y
  · have hy := hb' x hx
    rw [Real.norm_eq_abs] at hy
    rw [(ht x).mp hx,mul_one]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (hy.trans (le_abs_self _))).1
  · rw [image_eq_zero_of_notMem_tsupport hx,add_zero]
    exact mul_nonneg (abs_nonneg b) (hb ⟨x,rfl⟩).1

set_option maxHeartbeats 1600000 in
/-- Regular representation for a positive linear functional on the space of C¹ tests. -/
theorem c1_test_representation (J : (Model.X n → ℝ) → ℝ)
    (add : ∀ f g, ContDiff ℝ 1 f → HasCompactSupport f → ContDiff ℝ 1 g →
      HasCompactSupport g → J (f + g) = J f + J g)
    (smul : ∀ (r : ℝ) f, ContDiff ℝ 1 f → HasCompactSupport f → J (r • f) = r * J f)
    (nn : ∀ f, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) → 0 ≤ J f) :
    ∃ μ : Measure (Model.X n), μ.Regular ∧
      ∀ f, ContDiff ℝ 1 f → HasCompactSupport f → J f = ∫ x, f x ∂μ := by
  let I : c1TestSpace n →ₗ[ℝ] ℝ :=
    { toFun := fun f => J f.val
      map_add' := fun f g => add f.val g.val f.property f.val.hasCompactSupport
        g.property g.val.hasCompactSupport
      map_smul' := fun r f => smul r f.val f.property f.val.hasCompactSupport }
  have hpos (f : c1TestSpace n) (h : ∀ x, 0 ≤ (c1TestSpace n).subtype f x) :
      0 ≤ I f := by
    change 0 ≤ J f.val
    exact nn f.val f.property f.val.hasCompactSupport h
  obtain ⟨μ,hμ,h⟩ := positive_test_representation
    (S := Model.X n) (D := ↥(c1TestSpace n)) (T := (c1TestSpace n).subtype)
    (J := I) (majorize := c1_test_majorize (n := n)) (nn := fun u h => hpos u h)
  refine ⟨μ,hμ,?_⟩
  intro f hf hc
  let y : C_c(Model.X n,ℝ) := ⟨⟨f,hf.continuous⟩,hc⟩
  let u : c1TestSpace n := ⟨y,hf⟩
  exact h u

end Crossing.Contact
end
