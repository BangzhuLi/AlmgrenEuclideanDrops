import Frontier.SmallOrderedPair

/-! On either side of an arbitrarily thin strip, discrepancies with the
oriented tangent half-space have negligible volume at every reduced point. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {δ ε : ℝ}

theorem reduced_off_strip (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A : Set (Model.X n), MeasurableSet A →
      A ⊆ ball x (2*r) →
      ((∀ y ∈ A, y ∈ E ∧ δ*r ≤ inner ℝ (y-x) (outerNormal E x)) ∨
       (∀ y ∈ A, y ∈ Eᶜ ∧ inner ℝ (y-x) (outerNormal E x) ≤ -(δ*r))) →
        volume.real A ≤ ε * r^n := by
  obtain ⟨c,hc,H⟩ := phase_volume_density hn
  obtain ⟨R,hR,hp⟩ := H he hv x hx
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
    ordered_pair_small hn he hv hx (show 0 < c*δ^n*ε by positivity)] with r hr hr' ho
  change 0 < r at hr
  have hdR := mul_le_of_le_one_left hr.le hd'
  have hl := hp _ (mul_pos hd hr) (hdR.trans_lt hr')
  have hw := (reduced_normal_limit hx).1
  have hball : ball x (δ*r) ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  have hb (z : Model.X n) (hz : z ∈ ball x (δ*r)) :
      |inner ℝ (z-x) (outerNormal E x)| < δ*r := by
    have ht := abs_real_inner_le_norm (z-x) (outerNormal E x)
    rw [hw,mul_one,← dist_eq_norm] at ht
    exact ht.trans_lt (mem_ball.mp hz)
  intro A hm ha hside
  apply le_of_mul_le_mul_left _ (show 0 < c*(δ*r)^n by positivity)
  have heq : c*(δ*r)^n * (ε * r^n) = c*δ^n*ε * (r^n)^2 := by
    rw [mul_pow]; ring
  rw [heq]
  rcases hside with h | h
  · refine (mul_le_mul_of_nonneg_right (hl Eᶜ (by simp)).le measureReal_nonneg).trans ?_
    refine ho _ _ (he.1.compl.inter measurableSet_ball) hm
      (inter_subset_inter_right _ hball) (fun y hy => ⟨(h y hy).1,ha hy⟩) ?_
    intro z hz y hy
    have hu := (abs_lt.mp (hb z hz.2)).2
    have ht := (h y hy).2
    rw [inner_sub_left] at hu ht ⊢
    linarith
  · refine (mul_le_mul_of_nonneg_right (hl E (by simp)).le measureReal_nonneg).trans ?_
    rw [mul_comm]
    refine ho _ _ hm (he.1.inter measurableSet_ball) (fun z hz => ⟨(h z hz).1,ha hz⟩)
      (inter_subset_inter_right _ hball) ?_
    intro z hz y hy
    have hu := (abs_lt.mp (hb y hy.2)).1
    have ht := (h z hz).2
    rw [inner_sub_left] at hu ht ⊢
    linarith

end Crossing.Contact
end
