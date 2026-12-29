module

public import Frontier.LiftedNormal

@[expose] public section

/-! Signed distance has a one-sided modulus with the vertical factor
at the initial slope. This form admits a direct extension by cones. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_near (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hM : 0 < M)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M)
    (hb : height (envelope K) δ y * W (slope (envelope K) u δ y) ≤ M) :
    let p := slope (envelope K) u δ
    liftedDist (p x) (p y) ≤ reciprocalW (p x) →
    signedSupport K y - signedSupport K x ≤
      ((2 * Real.sqrt (1+4*M/r) + 2)*M) * reciprocalW (p x) * liftedDist (p x) (p y) := by
  intro p hd
  let s := height (envelope K) δ
  let D := liftedDist (p x) (p y)
  let A := Real.sqrt (1 + 4*M/r)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hρ := reciprocalW_pos (p x)
  have hD : 0 ≤ D := liftedDist_nonneg _ _
  have h' : reciprocalW (p y) ≤ 2 * reciprocalW (p x) := by
    have ha' : |reciprocalW (p x) - reciprocalW (p y)| ≤ D :=
      le_add_of_nonneg_left (norm_nonneg _)
    linarith only [(abs_le.mp (ha'.trans hd)).1]
  obtain ⟨e,he⟩ := signedSupport_max hn hk y
  have htilt : ‖e-normal (p x)‖ ≤ (2*A+1)*reciprocalW (p x) := by
    refine (norm_sub_le_norm_sub_add_norm_sub e (normal (p y)) (normal (p x))).trans ?_
    have h₁ : ‖e - normal (p y)‖ ≤ A*reciprocalW (p y) :=
      lifted_tilt hn hk hu hδ hy hr hi he hb
    have h₂ : ‖normal (p y)-normal (p x)‖ ≤ reciprocalW (p x) := by
      rw [norm_sub_rev]
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hd
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h' hA]
  have hinv : max ‖x-y‖ |s x-s y| ≤ M * D := lifted_inverse hk hu hδ hx hy hM ha hb
  have hx' : ‖y-x‖ ≤ M * D := by
    rw [norm_sub_rev]
    exact (le_max_left _ _).trans hinv
  have h₁ : inner ℝ (e-normal (p x)) (y-x) ≤ (2*A+1)*reciprocalW (p x)*(M*D) :=
    (real_inner_le_norm _ _).trans (mul_le_mul htilt hx' (norm_nonneg _) (by positivity))
  have h₂ : inner ℝ (normal (p x)) (y-x) ≤ reciprocalW (p x)*(M*D) :=
    (lifted_forward hk hu hδ hx hy ha).1.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((le_max_right _ _).trans hinv)) hρ.le)
  have h₃ := signedSupport_lower hk he x
  rw [← neg_sub y x,inner_neg_right] at h₃
  rw [inner_sub_left] at h₁
  change _ ≤ ((2*A+2)*M)*reciprocalW (p x)*D
  linarith only [h₁,h₂,h₃]

end Crossing.Contact
end
