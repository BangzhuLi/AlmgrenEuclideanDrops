module

public import Frontier.LiftedDepth

@[expose] public section

/-! A uniform tilt estimate at any closest supporting direction. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_tilt (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K)
    (hr : 0 < r) (hi : InnerSpheres K r) (he : SignedMax K x e)
    (ha : height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ M) :
    let p := slope (envelope K) u δ x
    ‖e-normal p‖ ≤ Real.sqrt (1 + 4*M/r) * reciprocalW p := by
  intro p
  have h := signed_foot_test hn hk hr hi hx he (norm_normal_lt_one p).le
  have ha' : inner ℝ (normal p) (x + (r/2) • (normal p-e) - x) ≤ M * reciprocalW p ^ 2 :=
    (lifted_forward hk hu hδ hx h ha).2
  rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm] at ha'
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (reciprocalW_pos _).le)
  rw [mul_pow,norm_sub_sq_real,he.1]
  have hM : 0 < M := (mul_pos (envelope_height_positive hk hδ hx) (W_pos _)).trans_le ha
  rw [Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← mul_assoc r (1 + _),mul_add r 1,← mul_div_assoc,mul_div_cancel_left₀ _ hr.ne']
  linarith only [ha',congrArg (r * ·) (reciprocalW_sq p)]

end Crossing.Contact
end
