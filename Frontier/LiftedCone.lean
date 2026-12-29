module

public import Frontier.LiftedWeight

@[expose] public section

/-! Prescribe a nonnegative datum on a slope graph. Extend by cones in
the lifted distance. Near the equator only cones of comparable height
can be active. No surjectivity or measurable inverse is needed. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

variable {A : ℝ} {q p : Model.X n} {a : ℝ}

def liftedCone (A a : ℝ) (p q : Model.X n) : ℝ :=
  a - 2*A*reciprocalW p * liftedDist p q

theorem liftedCone_bound (hA : 0 ≤ A) (ha : a ≤ A * reciprocalW p ^ 2) (v : Model.X n) :
    liftedCone A a p v ≤ A * reciprocalW v ^ 2 := by
  unfold liftedCone
  have hd : reciprocalW p - reciprocalW v ≤ liftedDist p v :=
    (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hb := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2*A*reciprocalW p from mul_nonneg (by positivity) (reciprocalW_pos _).le)
  linarith only [ha,hb,mul_nonneg hA (sq_nonneg (reciprocalW p - reciprocalW v))]

theorem liftedCone_slope (hA : 0 ≤ A) (ha : a ≤ A * reciprocalW p ^ 2)
    (hq : 0 < liftedCone A a p q) (v : Model.X n) :
    liftedCone A a p q - liftedCone A a p v ≤ 4*A*reciprocalW q*liftedDist q v := by
  have hp := reciprocalW_pos p
  have hA' : 0 < A := hA.lt_of_ne (by
    intro h
    have h' := h.symm
    simp [liftedCone,h'] at ha hq
    exact hq.not_ge ha)
  have hd : reciprocalW p - reciprocalW q ≤ liftedDist p q :=
    (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hq' : reciprocalW p ≤ 2 * reciprocalW q := by
    apply (mul_le_mul_iff_right₀ (mul_pos hA' hp)).mp
    unfold liftedCone at hq
    linarith only [ha,hq,mul_le_mul_of_nonneg_left hd (mul_pos hA' hp).le]
  unfold liftedCone
  have hz := liftedDist_nonneg q v
  linarith only [mul_le_mul_of_nonneg_left (liftedDist_triangle p q v)
    (show 0 ≤ 2*A*reciprocalW p by positivity),
    mul_le_mul_of_nonneg_right hq' (mul_nonneg hA hz)]

end Crossing.Contact
end
