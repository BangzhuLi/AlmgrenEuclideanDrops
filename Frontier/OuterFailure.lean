module

public import Frontier.OuterSequence

@[expose] public section

/-! Under failure of a uniform coefficient the exterior first moment on
the actual source dominates every fixed multiple of the error, uniformly
in the translation. This uses only an inball of the limit. -/
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem SquareFailure.exterior (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hm : Model.convexMin g v K)
    {p : Model.X n} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hb : closedBall p r ⊆ K)
    (C : ℝ) :
    ∀ᶠ j in atTop, ∀ u, C * η j < ∫ y in E j, outerHeight (S j) u y := by
  let B := 24 * n * v
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB : 0 < B := by unfold B; positivity
  have ht := h.small.const_mul (B * (C+v))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with j hj
  intro u
  have he := h.target j
  have hvol := he.2.2.trans hm.2.1.symm
  have hη := (h.bounds j).1.trans (h.bounds j).2.le
  have hle := asymmetry_sq_le_outerHeight hn hm.1 hr hr1 hb he.2.1.1 hvol u
  have htr := outerHeight_collar_integral hn hm.1 (h.body j) hη (h.upper j)
    (he.2.2.trans_ne ENNReal.ofReal_ne_top) u
  have hvK : volume.real K = v := by rw [measureReal_def,hm.2.1,ENNReal.toReal_ofReal hv.le]
  have hvE : volume.real (E j) = v := by rw [measureReal_def,he.2.2,ENNReal.toReal_ofReal hv.le]
  rw [hvK] at hle
  rw [hvE] at htr
  have h₁ : B * (C+v) * ε j < r := hj
  have h₂ := (mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos (h.asymm j).1)).trans_le
    (hle.trans (mul_le_mul_of_nonneg_left htr hB.le))
  rw [mul_assoc (B * (C+v)), ← h.width j, mul_assoc B] at h₂
  have hf := (mul_lt_mul_iff_right₀ hB).mp h₂
  rw [add_mul] at hf
  exact lt_of_add_lt_add_right hf

end Crossing.Contact
end
