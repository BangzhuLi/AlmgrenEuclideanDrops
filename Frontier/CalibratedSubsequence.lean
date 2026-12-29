module

public import Frontier.CalibratedFrequent

@[expose] public section

/-! Paper I §10.1 along the actual sequence selected from the negation
of the square-rate estimate, under a common quadratic support constant.
The losses may vanish. Only the positive asymmetries are denominators. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem CalibratedFailure.trunc_subsequence (h : CalibratedFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (S j) p w → ∀ y ∈ S j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)) :
    ∃ (L : ℝ) (k : ℕ → ℕ) (u : ℕ → Model.X n), 0 < L ∧ StrictMono k ∧
      (∀ i w, (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) ≤
        ∫ x in S (k i), min 1 (‖h.forward (k i) x-x-w‖ ^ 2)) ∧
      (∀ i, (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) ≤ L * d (k i)) ∧
      Tendsto (fun i => (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) /
        (Model.asymmetry K (E (k i)))^2) atTop (𝓝 0) := by
  obtain ⟨L,hL,hfr⟩ := h.frequent_trunc hn hv hg hm hc hch
  obtain ⟨k,hk,hw⟩ := extraction_of_frequently_atTop hfr
  choose u hmin hu using hw
  refine ⟨L,k,u,hL,hk,hmin,hu,?_⟩
  have hlim : Tendsto (fun i => L * ε (k i)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (h.failure.small.comp hk.tendsto_atTop).const_mul L
  refine squeeze_zero (fun i => div_nonneg (integral_nonneg fun _ =>
    le_min zero_le_one (sq_nonneg _)) (sq_nonneg _)) ?_ hlim
  intro i
  rw [div_le_iff₀ (sq_pos_of_pos (h.failure.asymm (k i)).1),mul_assoc,
    ← h.failure.width (k i)]
  exact (hu i).trans (mul_le_mul_of_nonneg_left (h.failure.bounds (k i)).2.le hL.le)

end Crossing.Contact
end
