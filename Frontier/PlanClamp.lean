import Frontier.GapIdentity
import Frontier.SmoothGradient
import Frontier.MovingCost

/-! Bound the effect of truncating a linear cost, with no second
moment of the target. The gradient error is integrated on the source. -/
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {R L T : ℝ} {a b x y : Model.X n}

def planClip (C t : ℝ) := max (-C) (min t C)

theorem planClip_error {s t C B : ℝ} (hB : 0 ≤ B) (h : |t| ≤ C+B) :
    |s-planClip C t| ≤ |s-t| + B := by
  apply (abs_sub_le s t _).trans
  refine add_le_add le_rfl (abs_le.mpr ⟨?_,?_⟩)
  · have h₁ : -C ≤ t+B := by linarith [(abs_le.mp h).1]
    have h₂ : min t C ≤ t+B := (min_le_left _ _).trans (le_add_of_nonneg_right hB)
    linarith only [show planClip C t ≤ t+B from max_le h₁ h₂]
  · apply sub_le_iff_le_add.mpr
    have h₁ : t-B ≤ min t C :=
      le_min (sub_le_self _ hB) (by linarith [(abs_le.mp h).2])
    linarith [show t-B ≤ planClip C t from h₁.trans (le_max_right _ _)]

theorem plan_gradient_clip_bound (hL : 0 ≤ L)
    (hx : ‖x‖ ≤ R) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) :
    |inner ℝ a (y-x) - planClip (L*(T+R)) (inner ℝ b (y-x))| ≤
      (T+R) * ‖a-b‖ + 3*L*max (‖y‖-T) 0 := by
  let d := max (‖y‖-T) 0
  have hd : 0 ≤ d := le_max_right _ _
  have hy : ‖y-x‖ ≤ T+R+d := by
    linarith [norm_sub_le y x,show ‖y‖-T ≤ d from le_max_left _ _]
  have ht : |inner ℝ b (y-x)| ≤ L*(T+R)+L*d := by
    rw [← mul_add]
    exact (abs_real_inner_le_norm b _).trans (mul_le_mul hb hy (norm_nonneg _) hL)
  refine (planClip_error (mul_nonneg hL hd) ht).trans ?_
  rw [← inner_sub_left]
  have hab : ‖a-b‖ ≤ L+L := (norm_sub_le _ _).trans (add_le_add ha hb)
  have he := (abs_real_inner_le_norm (a-b) _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  change _ ≤ (T+R) * ‖a-b‖ + 3*L*d
  linarith only [he,mul_le_mul_of_nonneg_right hab hd]

end Crossing.Contact
end
