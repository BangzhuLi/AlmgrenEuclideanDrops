module

public import Frontier.UniformSupport

@[expose] public section

open MeasureTheory
namespace Crossing.Contact

/-- Comparison of the two infimal costs uses the same coupling throughout.
No optimal plan, moment bound or nonempty coupling space is needed. -/
theorem squareCost_le_bregman {n : ℕ} {g : Model.X n → ℝ} {m : ℝ}
    (h : Model.uniform g m) (K E : Set (Model.X n)) :
    ENNReal.ofReal (m / 2) * Model.squareCost K E ≤ Model.bregman g K E := by
  unfold Model.bregman
  refine le_iInf fun π => le_iInf fun hπ => ?_
  let q := fun z : Model.X n × Model.X n => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)
  have hs : Model.squareCost K E ≤ ∫⁻ z, q z ∂π := iInf₂_le π hπ
  apply le_trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ ENNReal.ofReal (m / 2) from bot_le))
  rw [← lintegral_const_mul' _ q ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  unfold q
  rw [← ENNReal.ofReal_mul (div_nonneg h.1.le (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (uniform_support h z.1 z.2)

end Crossing.Contact

