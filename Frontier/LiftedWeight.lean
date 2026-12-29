module

public import Frontier.LiftedNear

@[expose] public section

/-! One constant works simultaneously on all slopes. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

def liftedScale (M R r : ℝ) : ℝ :=
  max (M+2*R) ((2 * Real.sqrt (1+4*M/r) + 2)*M)

theorem liftedScale_pos {R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) :
    0 < liftedScale M R r :=
  (show 0 < M+2*R by positivity).trans_le (le_max_left _ _)

theorem lifted_weight {R : ℝ} (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hM : 0 < M)
    (hR : 0 ≤ R) (hK : K ⊆ closedBall (0 : Model.X n) R)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M)
    (hb : height (envelope K) δ y * W (slope (envelope K) u δ y) ≤ M) :
    let p := slope (envelope K) u δ
    signedSupport K y - signedSupport K x ≤
      liftedScale M R r * reciprocalW (p x) * liftedDist (p x) (p y) := by
  intro p
  have hx' := reciprocalW_pos (p x)
  rcases le_total (liftedDist (p x) (p y)) (reciprocalW (p x)) with h|h
  · exact (lifted_near hn hk hu hδ hx hy hr hi hM ha hb h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hx'.le)
        (liftedDist_nonneg _ _))
  have hh : signedSupport K y - signedSupport K x ≤ -signedSupport K x := by
    linarith only [(signedSupport_nonpos_iff hn hk).mpr hy]
  refine hh.trans ((lifted_depth hn hk hu hδ hx hK ha).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx'.le)
    h hx'.le (mul_nonneg (liftedScale_pos hM hR).le hx'.le)

end Crossing.Contact
end
