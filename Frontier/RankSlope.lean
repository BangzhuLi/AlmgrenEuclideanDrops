module

public import Frontier.TangentGraphEuler
public import OAI.Analysis.BiholderTransport.Convexity.AlexandrovDerivative

@[expose] public section

/-! On an interior half-ball, the first-order Taylor error of a convex
function controls the square of the gradient increment. The larger ball
provides room for the descent step. No second derivatives are required. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}


theorem rank_slope_square (hc : ConvexOn ℝ (ball 0 R) U)
    (hd : ContDiffOn ℝ 1 U (ball 0 R))
    (hL : LipschitzOnWith L (gradient U) (ball 0 R)) (hl : 0 < (L:ℝ))
    (hx : x ∈ ball (0:T) (R/2)) (hy : y ∈ ball (0:T) (R/2)) :
    ‖gradient U y - gradient U x‖^2 ≤
      4*(L:ℝ)*(U y - U x - inner ℝ (gradient U x) (y-x)) := by
  have hs : ∀ a ∈ ball (0:T) R, ∀ b ∈ ball (0:T) R,
      U a + inner ℝ (gradient U a) (b-a) ≤ U b := by
    intro a ha b hb
    have hd' := (hd.contDiffAt (isOpen_ball.mem_nhds ha)).differentiableAt one_ne_zero
    exact OAI.WeakMTWTransport.gradient_subgradient_on hc ha hd'.hasFDerivAt b hb
  have hx' : ‖x‖ < R/2 := by simpa using hx
  have hy' : ‖y‖ < R/2 := by simpa using hy
  have hr : 0 < R := by linarith only [hx',norm_nonneg x]
  have hsub : ball (0:T) (R/2) ⊆ ball 0 R := ball_subset_ball (half_lt_self hr).le
  let w := gradient U y - gradient U x
  let a := 1 / (2*(L:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hw : ‖w‖ ≤ (L:ℝ)*R :=
    (lipschitzOnWith_iff_norm_sub_le.mp hL (hsub hy) (hsub hx)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hx',hy'])) hl.le)
  let z := y - a • w
  have hz : z ∈ ball (0:T) R := by
    rw [mem_ball,dist_zero_right]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    have ha' : a * ((L:ℝ)*R) = R/2 := by unfold a; field_simp
    linarith only [hy',ha',mul_le_mul_of_nonneg_left hw ha.le]
  have h1 := hs x (hsub hx) z hz
  have h2 := hs z hz y (hsub hy)
  have h3 : inner ℝ (gradient U z - gradient U y) (z-y) ≤ (L:ℝ)*‖z-y‖^2 := by
    rw [sq,← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (lipschitzOnWith_iff_norm_sub_le.mp hL hz (hsub hy)) (norm_nonneg _))
  have h4 : inner ℝ w (y-z) ≤
      U y - U x - inner ℝ (gradient U x) (y-x) + (L:ℝ)*‖z-y‖^2 := by
    unfold w
    simp only [inner_sub_left,inner_sub_right] at h1 h2 h3 ⊢
    linarith only [h1,h2,h3]
  rw [show y-z = a • w by unfold z; abel, real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_sub_rev z y,show y-z = a • w by unfold z; abel,norm_smul,Real.norm_of_nonneg ha.le] at h4
  have ha' : a - (L:ℝ)*a^2 = 1/(4*(L:ℝ)) := by unfold a; field_simp; ring
  have h5 : (a - (L:ℝ)*a^2)*‖w‖^2 ≤ U y-U x-inner ℝ (gradient U x) (y-x) := by
    linarith only [h4]
  rw [ha',one_div,inv_mul_le_iff₀ (by positivity)] at h5
  exact h5

end Crossing.Contact
end
