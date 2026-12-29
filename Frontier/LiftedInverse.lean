module

public import Frontier.LiftedSecant

@[expose] public section

/-! The sum metric on the two components of the upper hemisphere. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

def liftedDist (p q : Model.X n) : ℝ :=
  ‖normal p - normal q‖ + |reciprocalW p - reciprocalW q|

theorem liftedDist_nonneg (p q : Model.X n) : 0 ≤ liftedDist p q :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem liftedDist_comm (p q : Model.X n) : liftedDist p q = liftedDist q p := by
  unfold liftedDist
  rw [norm_sub_rev,abs_sub_comm]

theorem liftedDist_triangle (p q v : Model.X n) :
    liftedDist p v ≤ liftedDist p q + liftedDist q v := by
  unfold liftedDist
  have ht := norm_sub_le_norm_sub_add_norm_sub (normal p) (normal q) (normal v)
  have hs := abs_sub_le (reciprocalW p) (reciprocalW q) (reciprocalW v)
  linarith only [ht,hs]

theorem lifted_inverse (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K) (hM : 0 < M)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M)
    (hb : height (envelope K) δ y * W (slope (envelope K) u δ y) ≤ M) :
    let s := height (envelope K) δ
    let p := slope (envelope K) u δ
    max ‖x-y‖ |s x-s y| ≤ M * liftedDist (p x) (p y) := by
  intro s p
  let D := max ‖x-y‖ |s x-s y|
  have hD : 0 ≤ D := le_trans (norm_nonneg _) (le_max_left _ _)
  have hD' : D^2 ≤ ‖x-y‖^2 + (s x - s y)^2 := by
    unfold D
    rcases le_total ‖x-y‖ |s x-s y| with h|h
    · rw [max_eq_right h,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 := lifted_secant hk hu hδ hx hy ha
  have h2 := lifted_secant hk hu hδ hy hx hb
  change ‖x-y‖^2 + (s x - s y)^2 ≤ 2 * M *
    (inner ℝ (normal (p x)) (x-y) + reciprocalW (p x) * (s x - s y)) at h1
  change ‖y-x‖^2 + (s y - s x)^2 ≤ 2 * M *
    (inner ℝ (normal (p y)) (y-x) + reciprocalW (p y) * (s y - s x)) at h2
  rw [← neg_sub x y,norm_neg,inner_neg_right] at h2
  have hz : inner ℝ (normal (p x) - normal (p y)) (x-y) ≤
      ‖normal (p x) - normal (p y)‖ * D :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (norm_nonneg _))
  rw [inner_sub_left] at hz
  have hw : (reciprocalW (p x) - reciprocalW (p y)) * (s x-s y) ≤
      |reciprocalW (p x) - reciprocalW (p y)| * D := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  change D ≤ _
  rcases hD.eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg hM.le (liftedDist_nonneg _ _))
  apply (mul_le_mul_iff_left₀ h).mp
  unfold liftedDist
  linarith only [h1,h2,hD',mul_le_mul_of_nonneg_left hz hM.le,
    mul_le_mul_of_nonneg_left hw hM.le]

end Crossing.Contact
end
