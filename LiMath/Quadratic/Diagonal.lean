import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Diagonal domination for positive semidefinite forms.
Division by zero contributes zero. No inverse or rank assumption is used. -/
noncomputable section
namespace LiMath.Quadratic.Diagonal
open Finset
variable {ι : Type*} [Fintype ι]

def form (A : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * (∑ j, A i j * y j)

private lemma deform (A : ι → ι → ℝ) (x y z : ι → ℝ) (a : ℝ) :
    form A (fun i => x i - a * y i) z = form A x z - a * form A y z := by
  unfold form
  rw [Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma expand (A : ι → ι → ℝ) (hs : ∀ x y, form A x y = form A y x)
    (x y : ι → ℝ) (a : ℝ) :
    form A (fun i => x i - a * y i) (fun i => x i - a * y i) =
      form A x x - 2 * a * form A y x + a ^ 2 * form A y y := by
  rw [deform, hs x _, hs y _, deform, deform, hs x y]
  ring

/-- Energy controls the squared coordinate residual in the inverse diagonal metric. -/
theorem residual (A : ι → ι → ℝ) (d : ι → ℝ)
    (hs : ∀ x y, form A x y = form A y x)
    (hp : ∀ x, 0 ≤ form A x x)
    (hu : ∀ x, form A x x ≤ ∑ i, d i * (x i)^2) (x : ι → ℝ) :
    (∑ i, (∑ j, A i j * x j)^2 / d i) ≤ form A x x := by
  let r : ι → ℝ := fun i => ∑ j, A i j * x j
  let y : ι → ℝ := fun i => r i / d i
  have hpair : form A y x = ∑ i, (r i)^2 / d i := by
    unfold form
    refine sum_congr rfl fun i _ => ?_
    change r i / d i * r i = (r i)^2 / d i
    ring
  have hdiag : (∑ i, d i * (y i)^2) = ∑ i, (r i)^2 / d i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : d i = 0
    · simp [hi]
    · dsimp only [y]
      field_simp
  have h := hp (fun i => x i - 1 * y i)
  rw [expand A hs, hpair] at h
  have h' := (hu y).trans_eq hdiag
  change (∑ i, (r i)^2 / d i) ≤ form A x x
  linarith

/-- The zero-energy set equals the radical, including for singular forms. -/
theorem zero_iff (A : ι → ι → ℝ) (hs : ∀ x y, form A x y = form A y x)
    (hp : ∀ x, 0 ≤ form A x x) (x : ι → ℝ) :
    form A x x = 0 ↔ ∀ y, form A y x = 0 := by
  refine ⟨fun hx y => ?_, fun h => h x⟩
  by_contra hne
  let a := (form A y y + 1) / (2 * form A y x)
  have he : 2 * a * form A y x = form A y y + 1 := by
    dsimp only [a]
    field_simp
  have h := hp (fun i => y i - a * x i)
  rw [expand A hs, hs x y, he, hx] at h
  linarith

/-- A vanishing diagonal bound eliminates the corresponding residual row. -/
theorem row_zero (A : ι → ι → ℝ) (d : ι → ℝ)
    (hs : ∀ x y, form A x y = form A y x)
    (hp : ∀ x, 0 ≤ form A x x)
    (hu : ∀ x, form A x x ≤ ∑ i, d i * (x i)^2)
    {i : ι} (hi : d i = 0) (x : ι → ℝ) :
    (∑ j, A i j * x j) = 0 := by
  classical
  let e : ι → ℝ := fun j => if j = i then 1 else 0
  have he : form A e e = 0 := by
    apply le_antisymm _ (hp e)
    exact (hu e).trans (by simp [e, ite_pow, hi])
  have hz := (hs e x).trans ((zero_iff A hs hp e).mp he x)
  simpa [form, e] using hz

end LiMath.Quadratic.Diagonal
