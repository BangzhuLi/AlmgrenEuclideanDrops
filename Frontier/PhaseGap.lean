import Frontier.SmallOrderedPair

/-! Uniform volume lower bounds for both phases exclude separated centers. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x u v w : Model.X n} {δ c r : ℝ}

def PhasePairBound (E : Set (Model.X n)) (x w : Model.X n) (r L : ℝ) : Prop :=
  ∀ A B : Set (Model.X n), MeasurableSet A → MeasurableSet B →
    A ⊆ Eᶜ ∩ ball x (2*r) → B ⊆ E ∩ ball x (2*r) →
    (∀ z ∈ A, ∀ y ∈ B, inner ℝ (z - y) w ≤ 0) →
    volume.real A * volume.real B ≤ L * (r^n)^2

theorem PhasePairBound.no_gap (h : PhasePairBound E x w r ((c*δ^n)^2))
    (he : MeasurableSet E) (hw : ‖w‖ = 1) (hr : 0 < r)
    (hc : 0 < c) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : dist u x ≤ r) (hv : dist v x ≤ r)
    (hl : c*(δ*r)^n < volume.real (Eᶜ ∩ ball u (δ*r)))
    (hh : c*(δ*r)^n < volume.real (E ∩ ball v (δ*r))) :
    inner ℝ (v-u) w < 2*δ*r := by
  by_contra! hbad
  have hball (b : Model.X n) (hb : dist b x ≤ r) : ball b (δ*r) ⊆ ball x (2*r) := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z b x, mem_ball.mp hz,
      mul_le_of_le_one_left hr.le hd'])
  have hdv (z b : Model.X n) (hz : z ∈ ball b (δ*r)) : inner ℝ (z-b) w < δ*r := by
    have ht := real_inner_le_norm (z-b) w
    rw [hw,mul_one,← dist_eq_norm] at ht
    exact ht.trans_lt (mem_ball.mp hz)
  have hi := h (Eᶜ ∩ ball u (δ*r)) (E ∩ ball v (δ*r))
    (he.compl.inter measurableSet_ball) (he.inter measurableSet_ball)
    (inter_subset_inter_right _ (hball u hu)) (inter_subset_inter_right _ (hball v hv)) (by
      intro z hz y hy
      have hz' := hdv z u hz.2
      have hy' := hdv v y (mem_ball.mpr ((dist_comm v y).trans_lt (mem_ball.mp hy.2)))
      rw [inner_sub_left] at hbad hz' hy' ⊢
      linarith)
  have hp : 0 < c * (δ*r)^n := by positivity
  have hgt := (mul_lt_mul_of_pos_right hl hp).trans_le (mul_le_mul_of_nonneg_left hh.le (hp.trans hl).le)
  have heq : c*(δ*r)^n * (c*(δ*r)^n) = (c*δ^n)^2 * (r^n)^2 := by
    rw [mul_pow]; ring
  rw [heq] at hgt
  exact (not_lt_of_ge hi) hgt

end Crossing.Contact
end
