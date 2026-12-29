module

public import Frontier.BoundaryMotion

@[expose] public section

/-! Derivatives along a curve of the gap below an enclosing sphere.
The bounds on the path use powers of the chord length, not a bound
on the fourth derivative of the gap itself. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def ballGap (R : ℝ) (u y : X) : ℝ := (R^2 - ‖y + u‖^2)/2

theorem ballGap_first {Y : ℝ → X} {t : ℝ} {v : X} (R : ℝ) (u : X)
    (h : HasDerivAt Y v t) :
    HasDerivAt (fun s => ballGap R u (Y s)) (-inner ℝ (Y t + u) v) t := by
  have h1 := h.add_const u
  have h2 := ((h1.inner ℝ h1).const_sub (R^2)).div_const (2:ℝ)
  simp only [real_inner_self_eq_norm_sq, real_inner_comm v (Y t + u)] at h2
  unfold ballGap
  convert h2 using 1
  rw [real_inner_comm (Y t + u) v]
  ring

theorem ballGap_second {Y V : ℝ → X} {t : ℝ} {v a : X} (u : X)
    (h : HasDerivAt Y v t) (h' : HasDerivAt V a t) (he : V t = v) :
    HasDerivAt (fun s => -inner ℝ (Y s + u) (V s))
      (-(inner ℝ (Y t + u) a + inner ℝ v v)) t := by
  convert ((h.add_const u).inner ℝ h').neg using 1
  rw [he,add_comm]

theorem ballGap_third {Y V A : ℝ → X} {t : ℝ} {b : X} (u : X)
    (h : HasDerivAt Y (V t) t) (h' : HasDerivAt V (A t) t) (h'' : HasDerivAt A b t) :
    HasDerivAt (fun s => -(inner ℝ (Y s + u) (A s) + inner ℝ (V s) (V s)))
      (-(inner ℝ (Y t + u) b + 3 * inner ℝ (V t) (A t))) t := by
  convert (((h.add_const u).inner ℝ h'').add (h'.inner ℝ h')).neg using 1
  rw [real_inner_comm (A t) (V t)]
  ring

theorem ballGap_fourth {Y V A B : ℝ → X} {t : ℝ} {c : X} (u : X)
    (h : HasDerivAt Y (V t) t) (h' : HasDerivAt V (A t) t)
    (h'' : HasDerivAt A (B t) t) (h''' : HasDerivAt B c t) :
    HasDerivAt (fun s => -(inner ℝ (Y s + u) (B s) + 3 * inner ℝ (V s) (A s)))
      (-(inner ℝ (Y t + u) c + 4 * inner ℝ (V t) (B t) + 3 * ‖A t‖^2)) t := by
  convert (((h.add_const u).inner ℝ h''').add
    ((h'.inner ℝ h'').const_mul 3)).neg using 1
  rw [real_inner_self_eq_norm_sq]
  ring

/-- The middle square in the fourth derivative has a favorable sign. -/
theorem ballGap_fourth_bound {R C r : ℝ} {y u v a b c : X}
    (hy : ‖y + u‖ ≤ R) (hv : ‖v‖ ≤ C*r) (hb : ‖b‖ ≤ C*r^3) (hc : ‖c‖ ≤ C*r^4) :
    -(inner ℝ (y + u) c + 4 * inner ℝ v b + 3 * ‖a‖^2) ≤ (R*C + 4*C^2)*r^4 := by
  have h1 := (abs_real_inner_le_norm (y+u) c).trans
    (mul_le_mul hy hc (norm_nonneg _) ((norm_nonneg _).trans hy))
  have h2 := (abs_real_inner_le_norm v b).trans
    (mul_le_mul hv hb (norm_nonneg _) ((norm_nonneg _).trans hv))
  linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1, sq_nonneg ‖a‖]

end Crossing.Contact
end
