module

public import Frontier.EnvelopeTransfer

@[expose] public section

/-! Stability of supporting planes and regularized slopes at moving interior
points. Neither boundary convergence of the fields nor a uniform curvature
estimate for the approximating bodies is assumed. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {x v : Model.X n} {S : ℕ → Set (Model.X n)}
  {u : ℕ → Model.X n → Model.X n} {z : ℕ → Model.X n}

/-- An entire fixed-radius ball about each moving point eventually lies
in the moving body. This follows from Hausdorff convergence and convexity. -/
theorem hausdorff_moving_inball (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hx : x ∈ interior K) (hz : Tendsto z atTop (𝓝 x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, closedBall (z j) r ⊆ S j := by
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds hr),hz.eventually (ball_mem_nhds x hr)]
    with j hj hj' y hy
  have hn := (hs j).2.2.mono interior_subset
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hn (hk.2.2.mono interior_subset)
    (hs j).1.isBounded hk.1.isBounded
  refine mem_of_ball_approximation (hs j).1.isComplete hn (hs j).2.1 hr ?_
  intro w hw
  apply exists_dist_lt_of_hausdorffDist_lt' _ hj hf
  apply hsub
  rw [mem_closedBall] at hy hw ⊢
  have hrr : r+r+r = R := by unfold r; ring
  linarith only [hrr,hw,hy,hj',dist_triangle w y x,dist_triangle y (z j) x]

/-- If a sequence of supports converges, the values of the envelopes
converge and the limiting vector supports the limiting envelope. -/
theorem envelope_cluster_support (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hx : x ∈ interior K) (hz : Tendsto z atTop (𝓝 x))
    (hu : ∀ᶠ j in atTop, ∀ y ∈ S j,
      envelope (S j) (z j) + ⟪u j (z j),y-z j⟫ ≤ envelope (S j) y)
    (hv : Tendsto (fun j => u j (z j)) atTop (𝓝 v)) :
    Tendsto (fun j => envelope (S j) (z j)) atTop (𝓝 (envelope K x)) ∧
    ∀ y ∈ K, envelope K x + ⟪v,y-x⟫ ≤ envelope K y := by
  obtain ⟨R,hR,hR'⟩ := LiMath.Analysis.bounded_of_hausdorff hk.1
    (hk.2.2.mono interior_subset) (fun j => (hs j).1)
    (fun j => (hs j).2.2.mono interior_subset) hd
  obtain ⟨w,hw⟩ := envelope_support hk.1 hk.2.1 hx
  let ε := fun j => hausdorffDist (S j) K + 1/((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero] using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (j : ℕ) : hausdorffDist (S j) K < ε j := lt_add_of_pos_right _ (by positivity)
  have he'' (j : ℕ) : hausdorffDist K (S j) < ε j := by
    rw [hausdorffDist_comm]
    exact he' j
  obtain ⟨r,hr,hb⟩ := hausdorff_moving_inball hk hs hd hx hz
  have hl := (((tendsto_const_nhds (x := w)).inner (𝕜 := ℝ) (hz.sub_const x)).const_add
    (envelope K x)).sub (he.const_mul (‖w‖+R))
  rw [sub_self,inner_zero_right,mul_zero,add_zero,sub_zero] at hl
  have hr' := (((hv.norm.add_const R).mul he).const_add (envelope K x)).sub
    (hv.inner (𝕜 := ℝ) (hz.const_sub x))
  rw [sub_self,inner_zero_right,mul_zero,add_zero,sub_zero] at hr'
  have hlim : Tendsto (fun j => envelope (S j) (z j)) atTop (𝓝 (envelope K x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr' ?_ ?_
    · filter_upwards [hb] with j hj
      exact envelope_support_transfer hk (hs j) hR (hR' j) (he' j) hw
        (hj (mem_closedBall_self hr.le))
    · filter_upwards [hu] with j hj
      have hh := envelope_support_transfer (hs j) hk (hR' j) hR (he'' j) hj (interior_subset hx)
      change envelope (S j) (z j) ≤ envelope K x + (‖u j (z j)‖+R)*ε j - ⟪u j (z j),x-z j⟫
      linarith only [hh]
  refine ⟨hlim,?_⟩
  intro y hy
  have ht := (hlim.add (hv.inner (𝕜 := ℝ) (hz.const_sub y))).sub
    ((hv.norm.add_const R).mul he)
  rw [mul_zero,sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [hu] with j hj
  exact envelope_support_transfer (hs j) hk (hR' j) hR (he'' j) hj hy

end Crossing.Contact
end