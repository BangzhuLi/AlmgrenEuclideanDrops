module

public import Frontier.ChordBall

@[expose] public section

/-! Tangential lower bound with upper control only on the two signed
values and the chord length. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


def chordTangentConstant (c r M : ℝ) := 1 / (2 * (2 * (1/(2*c)) + r + 2*M))

theorem chord_tangent_scalar {d q w : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hM : 0 ≤ M)
    (hs : s ≤ r/2) (hd : d ≤ r/2) (hq : q ≤ 2*M)
    (hw : |w| ≤ q/2) (h : w ≤ s-d)
    (he : q^2 + 2*(1/(2*c)+d)*w + (1/(2*c)+d)^2 ≤ (1/(2*c)+s)^2) :
    w + chordTangentConstant c r M * q^2 ≤ s-d := by
  have hp := (le_abs_self w).trans hw
  have hh := (neg_le_abs w).trans hw
  have hw' := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hh)
  have hb : 2*(1/(2*c)) + s + d + w ≤ 2*(1/(2*c)) + r + 2*M := by
    linarith only [hs,hd,hp,hq,hM]
  have hf := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)
  rw [← le_sub_iff_add_le',chordTangentConstant,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [he,hw',hf,sq_nonneg q]

theorem signed_tangent_gain (hn : 1 ≤ n) (hk : Model.body K)
    (hq : QuadraticSupport K c) (hc : 0 < c)
    (hr : 0 < r) (hM : 0 ≤ M)
    (hx : SignedMax K x u)
    (hd : signedSupport K x ≤ r/2) (hs : signedSupport K y ≤ r/2)
    (ht : ‖y-x‖ ≤ 2*M) (hu : |inner ℝ u (y-x)| ≤ ‖y-x‖/2) :
    inner ℝ u (y-x) + chordTangentConstant c r M * ‖y-x‖^2 ≤
      signedSupport K y - signedSupport K x := by
  let R := 1/(2*c)
  let d := signedSupport K x
  have hb := signed_ball_lower hk (fun _ hy => hq.outer_ball hc (signedMax_outer hk hx) hy) hn y
  change ‖y - (x - d • u - R • u)‖ ≤ R + signedSupport K y at hb
  rw [show y - (x - d • u - R • u) = (y-x) + (R+d) • u by module] at hb
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx.1,one_pow,mul_one,
    real_inner_smul_right,real_inner_comm u (y-x)] at hh
  apply chord_tangent_scalar hc hr hM hs hd ht hu (signedSupport_lower hk hx y)
  change ‖y-x‖ ^ 2 + 2 * (R+d) * inner ℝ u (y-x) + (R+d)^2 ≤ (R + signedSupport K y)^2
  linarith only [hh]

end Crossing.Contact
end
