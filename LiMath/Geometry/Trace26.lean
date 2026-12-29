module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Crossing Structure R26. Finite algebra for reflected contact frames.
The geometric moving-contact inequality is an input, not a conclusion.
-/
namespace LiMath.Geometry.Trace26
open Finset
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Coordinate pairing. -/
def pairing (x y : J → ℝ) := ∑ j, x j * y j

/-- The Householder transform, equal to the identity for a zero direction. -/
def reflect (d x : J → ℝ) (j : J) :=
  x j - (2 * pairing d x / pairing d d) * d j

/-- Orthogonality for every direction, including coinciding contacts. -/
theorem reflect_pairing (d x y : J → ℝ) :
    pairing (reflect d x) (reflect d y) = pairing x y := by
  by_cases hz : pairing d d = 0
  · have hr (v : J → ℝ) : reflect d v = v := by
      funext j
      simp [reflect, hz]
    rw [hr, hr]
  let a := 2 * pairing d x / pairing d d
  let b := 2 * pairing d y / pairing d d
  have ha : a * pairing d d = 2 * pairing d x := div_mul_cancel₀ _ hz
  change ∑ j, (x j - a * d j) * (y j - b * d j) = pairing x y
  calc
    _ = ∑ j, (x j * y j - a * (d j * y j) - b * (d j * x j) +
                 (a * b) * (d j * d j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = pairing x y - a * pairing d y - b * pairing d x +
            (a * b) * pairing d d := by
      simp only [pairing, sum_add_distrib, sum_sub_distrib, mul_sum]
    _ = pairing x y := by
      have hb : b * pairing d d = 2 * pairing d y := div_mul_cancel₀ _ hz
      have hab : a * b * pairing d d = b * pairing d x + a * pairing d y := by
        linarith only [congrArg (fun v : ℝ => b * v) ha, congrArg (fun v : ℝ => a * v) hb]
      rw [hab]
      ring

/-- A reflection with direction y-x sends x to y whenever they have equal norm. -/
theorem reflect_target (x y : J → ℝ) (hs : pairing x x = pairing y y) :
    reflect (fun j => y j - x j) x = y := by
  let d := fun j => y j - x j
  have he : 2 * pairing d x + pairing d d = pairing y y - pairing x x := by
    simp only [pairing, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [d]
    ring
  by_cases hz : pairing d d = 0
  · have hz' : ∀ j ∈ (univ : Finset J), d j * d j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (d j))).mp hz
    funext j
    have hj : d j = 0 := by
      rcases mul_eq_zero.mp (hz' j (mem_univ j)) with h | h <;> exact h
    change x j - _ * d j = y j
    rw [hj, mul_zero, sub_zero]
    exact (sub_eq_zero.mp hj).symm
  have hratio : 2 * pairing d x / pairing d d = -1 := by
    rw [div_eq_iff hz]
    linarith
  funext j
  change x j - 2 * pairing d x / pairing d d * d j = y j
  rw [hratio]
  dsimp [d]
  ring

/-- Jensen bound for a possibly indefinite quadratic form along a single
affine family. Here q i = S[a_i], c i = S(a_i,bar a), and z = S[bar a]. -/
theorem signed_average (w q c : I → ℝ) (z : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hcenter : ∑ i, w i * c i = z)
    (hspan : ∀ i, q i - 2 * c i + z ≤ 0) :
    ∑ i, w i * q i ≤ z := by
  have hh : ∑ i, w i * q i ≤ ∑ i, (2 * (w i * c i) - w i * z) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hw i) (hspan i)]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hcenter, hm] at hh
  linarith

/-- Two signed variances assemble the lower-test trace inequality.
trS and z are the trace and the value on the mean normal. q,c are
the normal data of signed_average. u,t give the reflected columns,
s their values on the column means and D the contact curvature costs. -/
theorem lower_trace (w q c : I → ℝ) (trS z : ℝ)
    (u t D : I → J → ℝ) (s : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hc : ∑ i, w i * c i = z)
    (hn : ∀ i, q i - 2 * c i + z ≤ 0)
    (hframe : ∀ i, trS - q i = ∑ j, u i j)
    (ht : ∀ j, ∑ i, w i * t i j = s j)
    (hv : ∀ i j, u i j - 2 * t i j + s j ≤ 0)
    (hmove : ∀ j, s j ≤ ∑ i, w i * D i j) :
    trS - z ≤ ∑ i, w i * ∑ j, D i j := by
  calc
    _ ≤ trS - ∑ i, w i * q i :=
      sub_le_sub_left (signed_average w q c z hw hm hc hn) _
    _ = ∑ i, w i * (trS - q i) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul]
    _ = ∑ j, ∑ i, w i * u i j := by
      simp only [hframe, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ j, ∑ i, w i * D i j := by
      apply sum_le_sum
      intro j _
      exact le_trans (signed_average w (fun i => u i j) (fun i => t i j)
        (s j) hw hm (ht j) (fun i => hv i j)) (hmove j)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]

/-- Diagonal quadratic majorization implies a sum-of-squares remainder.
The universal test is the bound after expanding the nonnegative block form.
A zero denominator contributes zero by the field convention. -/
theorem deficit (w L : I → ℝ) (r : I → J → ℝ) (gap : ℝ)
    (htest : ∀ h : I → J → ℝ, 0 ≤ gap +
      ∑ i, w i * ∑ j, (2 * r i j * h i j + L i * (h i j)^2)) :
    ∑ i, w i * ∑ j, (r i j)^2 / L i ≤ gap := by
  have h := htest (fun i j => -(r i j / L i))
  have aux (a b : ℝ) : 2 * a * -(a / b) + b * (-(a / b)) ^ 2 = -(a^2 / b) := by
    by_cases hb : b = 0
    · simp [hb]
    calc
      _ = -(2 * a * (a / b)) + (b * (a / b)) * (a / b) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hb]; ring
  simp only [aux] at h
  simp only [sum_neg_distrib, mul_neg] at h
  linarith only [h]

end
end LiMath.Geometry.Trace26
