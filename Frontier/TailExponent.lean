import Frontier.FirstMomentTail

/-! Transfer a bound for the exterior first moment to the full centered
transport cost without a smallness assumption on the gap. -/
namespace Crossing.Contact

theorem exterior_offset_bound {v L R a A s d G I : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hA : 0 < A) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hs : d ≤ s) (hG : 0 ≤ G)
    (hi : a/2 * I ≤ 2*v*(G+A*s) + 4*(L*R)*v*d) :
    2*I + 2*R*d ≤ ((8*v*(1+A) + 16*(L*R)*v)/a + 2*R) * (G+s) := by
  have hs₀ := hd.trans hs
  have hds : d ≤ G+s := hs.trans (le_add_of_nonneg_left hG)
  have h1 : G+A*s ≤ (1+A)*(G+s) := by
    linarith only [mul_nonneg hA.le hG, hs₀]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*v by positivity)
  have h3 := mul_le_mul_of_nonneg_left hds (show 0 ≤ 4*(L*R)*v by positivity)
  rw [add_mul,div_mul_eq_mul_div]
  refine add_le_add ((le_div_iff₀ ha).mpr ?_) (mul_le_mul_of_nonneg_left hds (by positivity))
  linarith only [hi,h2,h3]

end Crossing.Contact
