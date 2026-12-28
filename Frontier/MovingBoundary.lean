import Frontier.MovingChart

/-! Cover the limiting boundary and all sufficiently late approximating
boundaries by one finite collection of balls. The same normal directions
and the same index set work for every prescribed smaller radius. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K S : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
    {p q u : Model.X n} {r c δ : ℝ}

/-- This estimate is uniform over all choices of contact points.
It does not use a lower curvature bound for the moving bodies. -/
theorem fixed_normal_close (hk : Model.body K) (hs : ∀ j, Model.body (A j))
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0)) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ p q u, Outer K p u → Outer (A j) q u → dist q p < δ := by
  have ht : Tendsto (fun j => hausdorffDist (A j) K +
      Real.sqrt (2 * hausdorffDist (A j) K / c)) atTop (𝓝 0) := by
    simpa using hd.add (((hd.const_mul 2).div_const c).sqrt)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  exact fun _ _ _ hp hq => (fixed_normal_dist hk (hs j) hp hq hc hquad).trans_lt hj

/-- A common finite net for the boundary and its moving counterparts.
The centers are actual points of the limiting boundary. -/
theorem fixed_normal_cover (hk : Model.body K) (hs : ∀ j, Model.body (A j))
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0)) (hδ : 0 < δ) :
    ∃ I : Finset (frontier K),
      (∀ x ∈ frontier K, ∃ i ∈ I, dist x (i : Model.X n) < δ/2) ∧
      ∀ᶠ j in atTop, ∀ x ∈ frontier (A j), ∃ i ∈ I, dist x (i : Model.X n) < δ := by
  have h0 := half_pos hδ
  have hf : IsCompact (frontier K) := hk.1.of_isClosed_subset isClosed_frontier hk.1.isClosed.frontier_subset
  obtain ⟨I,hI⟩ := hf.elim_finite_subcover
    (fun i : frontier K => ball (i : Model.X n) (δ/2)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self h0⟩)
  have hnet (x : Model.X n) (hx : x ∈ frontier K) :
      ∃ i ∈ I, dist x (i : Model.X n) < δ/2 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hm,hx⟩ := mem_iUnion.mp hi
    exact ⟨i,hm,mem_ball.mp hx⟩
  refine ⟨I,hnet,?_⟩
  filter_upwards [fixed_normal_close hk hs hc hquad hd h0] with j hj
  intro x hx
  obtain ⟨w,hw⟩ := frontier_outer (hs j).1.isClosed (hs j).2.1 (hs j).2.2 hx
  obtain ⟨y,hy⟩ := outer_in_direction hk hw.2.1
  obtain ⟨i,hi,hiy⟩ := hnet y (outer_on_frontier hy)
  exact ⟨i,hi,(dist_triangle x y i).trans_lt (by linarith only [hiy,hj y x w hy hw])⟩

end Crossing.Contact
end
