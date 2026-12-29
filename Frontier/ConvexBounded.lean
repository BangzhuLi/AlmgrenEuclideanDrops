module

public import Frontier.CutTail
public import Mathlib.Tactic.Module

@[expose] public section

/-! A full-dimensional convex set of finite volume is bounded. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

/-- Every point of K is the endpoint of a cone over a fixed interior ball.
Its midpoint section contains a translate of a fixed positive-volume ball.
Such translates cannot lie arbitrarily far out in the finite-volume tail. -/
theorem convex_bounded_of_finite_volume {n : ℕ} {K : Set (Model.X n)}
    (hc : Convex ℝ K) (hm : MeasurableSet K) (hp : (interior K).Nonempty)
    (hf : volume K ≠ ⊤) : Bornology.IsBounded K := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hpos : 0 < volume (ball (0 : Model.X n) (r / 2)) :=
    measure_ball_pos volume 0 (half_pos hr)
  obtain ⟨R,hR⟩ := ((outside_volume_tendsto hm hf p).eventually (gt_mem_nhds hpos)).exists
  refine (isBounded_closedBall (x := p) (r := 2 * R + r)).subset ?_
  intro x hx
  rw [mem_closedBall]
  by_contra! hfar
  let m := p + (1 / 2 : ℝ) • (x - p)
  have hd : dist m p = (1 / 2 : ℝ) * dist x p := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold m
    rw [add_sub_cancel_left, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsub : ball m (r / 2) ⊆ K \ closedBall p R := by
    intro z hz
    rw [mem_ball] at hz
    constructor
    · have ha : p + (2 : ℝ) • (z - m) ∈ K := by
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← dist_eq_norm]
        linarith only [hz]
      have he : z = (1 / 2 : ℝ) • (p + (2 : ℝ) • (z - m)) + (1 / 2 : ℝ) • x := by
        unfold m
        module
      rw [he]
      exact hc ha hx (by norm_num) (by norm_num) (by norm_num)
    · rw [mem_closedBall, not_le]
      linarith only [hfar, hd, hz, dist_triangle_left m p z]
  have hle := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_ball_center] at hle
  exact (not_le_of_gt hR) hle

end Crossing.Contact
end
