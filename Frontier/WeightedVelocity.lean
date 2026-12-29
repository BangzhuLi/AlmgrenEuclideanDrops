module

public import Frontier.SphereGap

@[expose] public section

/-! Cancellation of the inverse chord scale in the weighted contact velocity. -/

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n d v w : X} {S : Module.End ℝ X} {A θ R H l J M : ℝ}

/-- A fourth-order estimate along the projected chord suffices to absorb
the velocity correction. The operator need only have nonnegative quadratic
form on the tangent space. -/
theorem weighted_velocity (hn : ‖n‖ = 1) (hd : d ≠ 0) (hv : inner ℝ n v = 0)
    (hkin : θ • v = w + l • d) (hchord : 2 * R * inner ℝ n d = -(‖d‖^2))
    (hR : 0 < R) (hH : R ≤ H) (hA : 0 < A) (hw : 1 / A ≤ θ) (hM : 0 ≤ M)
    (hpos : ∀ t, inner ℝ n t = 0 → 0 ≤ q S t)
    (hub : ∀ t, q S (P n t) ≤ J * ‖t‖^2)
    (h4 : q S (P n d) ≤ M * ‖d‖^4) :
    θ * q S v ≤ 2 * (A * (J + 4 * H^2 * M)) * ‖w‖^2 := by
  have hθ : 0 < θ := (one_div_pos.mpr hA).trans_le hw
  have hJ : 0 ≤ J := nonneg_of_mul_nonneg_left
    ((hpos _ (P_tangent hn d)).trans (hub d)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))
  have hnormal := congrArg (fun z => inner ℝ n z) hkin
  simp only [real_inner_smul_right, inner_add_right, hv, mul_zero] at hnormal
  have hscale : l * ‖d‖^2 = 2 * R * inner ℝ n w := by
    linarith only [congrArg (fun z : ℝ => l*z) hchord,
      congrArg (fun z : ℝ => 2*R*z) hnormal]
  have hbound : |inner ℝ n w| ≤ ‖w‖ := by
    simpa only [hn,one_mul] using abs_real_inner_le_norm n w
  have hsq : (inner ℝ n w)^2 ≤ ‖w‖^2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w)])
  have hHsq : R^2 ≤ H^2 := pow_le_pow_left₀ hR.le hH 2
  have hcorr : l^2 * q S (P n d) ≤ 4 * H^2 * M * ‖w‖^2 := by
    calc
      _ ≤ l^2 * (M * ‖d‖^4) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = 4 * R^2 * M * (inner ℝ n w)^2 := by
        rw [show l^2 * (M * ‖d‖^4) = M * (l * ‖d‖^2)^2 by ring, hscale]
        ring
      _ ≤ 4 * H^2 * M * ‖w‖^2 := by gcongr
  have hproj : θ • v = P n w + l • P n d := by
    have he := congrArg (P n) hkin
    rw [map_smul, map_add, map_smul, show P n v = v by rw [P_apply,hv,zero_smul,sub_zero]] at he
    exact he
  have hsc (t : ℝ) (z : X) : q S (t • z) = t^2 * q S z := by
    rw [q, map_smul, real_inner_smul_left, real_inner_smul_right, q]
    ring
  have hpar (a b : X) : q S (a+b) + q S (a-b) = 2 * (q S a + q S b) := by
    simp only [q, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right]
    ring
  have hminus : 0 ≤ q S (P n w - l • P n d) := by
    apply hpos
    rw [inner_sub_right, real_inner_smul_right, P_tangent hn, P_tangent hn, mul_zero, sub_zero]
  have hsum := hpar (P n w) (l • P n d)
  rw [← hproj, hsc, hsc] at hsum
  have hupper : θ^2 * q S v ≤ 2 * (J + 4 * H^2 * M) * ‖w‖^2 := by
    linarith only [hsum, hminus, hub w, hcorr]
  have hsmall : θ⁻¹ ≤ A := by
    rw [← one_div, div_le_iff₀ hθ, mul_comm]
    exact (div_le_iff₀ hA).mp hw
  calc
    θ * q S v = θ⁻¹ * (θ^2 * q S v) := by field_simp
    _ ≤ θ⁻¹ * (2 * (J + 4 * H^2 * M) * ‖w‖^2) :=
      mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hθ.le)
    _ ≤ A * (2 * (J + 4 * H^2 * M) * ‖w‖^2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

end Crossing.Contact

