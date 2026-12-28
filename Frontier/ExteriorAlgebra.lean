import Frontier.OverlapBlock

/-! Remove the unnormalized prefactor while retaining an error linear
in the missing mass. -/
namespace Crossing.Contact

theorem exterior_cost_algebra {a b C D I M v c d : ℝ}
    (hv : 0 < v) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c+d = v)
    (hb : 0 ≤ b) (hC : C ≤ b*v) (hM : 0 ≤ M) (hD : D-C ≤ M)
    (hi : v*v*(a/2)*I + v*v * (c*(C-2*b*d)) ≤ v*v*(v+d)*D) :
    a/2 * I ≤ 2*v*M + 4*b*v*d := by
  have h1 : a/2 * I + c*(C-2*b*d) ≤ (v+d)*D := by
    apply le_of_mul_le_mul_left _ (mul_pos hv hv)
    linarith only [hi]
  have h2 := mul_le_mul_of_nonneg_left hD (add_nonneg hv.le hd)
  have h3 := mul_le_mul_of_nonneg_right hC hd
  have h4 := mul_le_mul_of_nonneg_right (show c ≤ v by linarith only [hcd,hd])
    (mul_nonneg hb hd)
  have h5 := mul_le_mul_of_nonneg_right (show d ≤ v by linarith only [hcd,hc]) hM
  linarith only [h1,h2,h3,h4,h5,congrArg (· * C) hcd]

end Crossing.Contact
