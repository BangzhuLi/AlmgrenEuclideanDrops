module

public import Frontier.ChordTube

@[expose] public section

/-! Uniformity in the level and in the mollification parameter, with
no assumption on the curvature of the resulting bodies. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem tubeLevel_quadratic_support (hn : 1 ≤ n) (hk : Model.body K)
    (hq : QuadraticSupport K c) (hc : 0 < c)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hM : 0 ≤ M) (hB : ∀ x ∈ S, ‖x‖ ≤ M)
    (hsmall : (4/r+M)*h ≤ 1/4) (hh' : h ≤ r/4)
    (hb : Model.body S) (he : S = {y | tubeLevel K k h y ≤ t})
    (hhi : ∀ y ∈ S, signedSupport K y ≤ r/4)
    (hsf : ∀ x ∈ frontier S, -(r/2) < signedSupport K x - h)
    (hne : ∀ x ∈ frontier S, gradient (tubeLevel K k h) x ≠ 0) :
    QuadraticSupport S (tubeChordConstant c r M) := by
  intro x v ho y hy
  let V := gradient (tubeLevel K k h) x
  have hx := hsf x (outer_on_frontier ho)
  have hv : ‖V‖ ≤ 2 :=
    tubeLevel_normal_bound hn hk hr hroll hp hs hpos hm hh hx (hB x ho.1) hsmall
  obtain ⟨ht,hu⟩ := chord_level_outer hb he (tubeLevel_smooth_strict hn hk hp hs hpos hm hh).1
    ho (hne x (outer_on_frontier ho))
  have hy' : tubeLevel K k h y ≤ t := by
    rw [he] at hy
    exact hy
  have hu' : inner ℝ V (y-x) = -(‖V‖ * inner ℝ v (x-y)) := by
    change V = ‖V‖ • v at hu
    conv_lhs => rw [hu]
    rw [real_inner_smul_left,inner_sub_right,inner_sub_right]
    ring
  have hw : 0 ≤ inner ℝ v (x-y) := by
    rw [← neg_le_neg_iff,neg_zero,← inner_neg_right,neg_sub]
    exact ho.2.2 y hy
  have hq' := mul_le_mul_of_nonneg_right hv hw
  have hd : ‖y-x‖ ≤ 2*M := (norm_sub_le y x).trans
    (by linarith only [hB x ho.1,hB y hy])
  by_cases htan : |inner ℝ V (y-x)| ≤ ‖y-x‖/4
  · have hsample (z : Model.X n) (hz : k z ≠ 0) :
        inner ℝ (gradient (signedSupport K) (x-h • z)) (y-x) +
          chordTangentConstant c r M * ‖y-x‖^2 ≤
        signedSupport K (y-h • z) - signedSupport K (x-h • z) := by
      have ha := chord_transfer_tangent
        (tubeLevel_sample_close hn hk hr hroll hp hs hpos hm hh hx (hB x ho.1) hsmall hz) htan
      have hx' := (signed_moll_collar hn hk hs hh hx).self_of_nhds z hz
      have h₁ := signed_sample_upper hn hk hs hh (hhi x ho.1) hh' hz
      have h₂ := signed_sample_upper hn hk hs hh (hhi y hy) hh' hz
      have h₃ := signed_tangent_gain hn hk hq hc hr hM
        ((signed_collar hn hk hr hroll).2.1 _ hx') h₁ h₂
      rw [sub_sub_sub_cancel_right] at h₃
      exact h₃ hd ha
    have hlow := tubeLevel_integrate_gain hn hk hr hroll hp hs hpos hm hh hx hsample
    change inner ℝ V (y-x) + _ ≤ _ at hlow
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    linarith only [hlow,hy',ht,hu',hq']
  · rw [hu',abs_neg,abs_of_nonneg (mul_nonneg (norm_nonneg _) hw)] at htan
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have h₁ : ‖y-x‖ ≤ 8 * inner ℝ v (x-y) := by linarith only [not_le.mp htan,hq']
    have h₂ := mul_le_mul h₁ hd (norm_nonneg _) (mul_nonneg (by norm_num) hw)
    linarith only [h₂,hw]

end Crossing.Contact
end
