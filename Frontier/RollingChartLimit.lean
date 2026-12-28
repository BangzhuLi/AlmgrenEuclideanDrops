import Frontier.MovingSource
import Frontier.RankComparison

/-! The rolling radius passes to the limit in the same directions.
For convex minimizers no separate lower curvature hypothesis is needed. -/
open Set Filter Metric
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
    {g : Model.X n → ℝ} {v r c δ : ℝ}

/-- Carry each closed interior ball through Hausdorff convergence.
Only the limiting body is assumed to have quadratic support. -/
theorem fixed_normal_limit_spheres (hk : Model.body K) (hs : ∀ j, Model.body (A j))
    (hi : ∀ j, InnerSpheres (A j) r)
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0)) :
    InnerSpheres K r := by
  intro p u hp x hx
  choose q hq using fun j => outer_in_direction (hs j) hp.2.1
  have ht := fixed_normal_tendsto hk hs hp hq hc hquad hd
  let X := fun j => x + (q j - p)
  have hm (j : ℕ) : X j ∈ A j := by
    apply hi j (q j) u (hq j)
    rw [mem_closedBall,dist_eq_norm,
      show X j - (q j - r • u) = x - (p - r • u) by unfold X; abel]
    rwa [mem_closedBall,dist_eq_norm] at hx
  choose y hy hnear using fun j => body_hausdorff_near hk (hs j) (hm j)
  have hX : Tendsto X atTop (𝓝 x) := by
    simpa [X] using (ht.sub_const p).const_add x
  have hY : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun j => hausdorffDist (A j) K + dist (X j) x) ?_ ?_
    · intro j
      refine (dist_triangle _ (X j) _).trans (add_le_add ?_ le_rfl)
      rw [dist_comm,dist_eq_norm]
      exact hnear j
    · simpa using hd.add (tendsto_iff_dist_tendsto_zero.mp hX)
  exact hk.1.isClosed.mem_of_tendsto hY (Eventually.of_forall hy)

theorem convex_min_limit_spheres (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hs : ∀ j, Model.body (A j))
    (hi : ∀ j, InnerSpheres (A j) r)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0)) :
    InnerSpheres K r := by
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  exact fixed_normal_limit_spheres hm.1 hs hi hc hq hd

/-- A common finite family on arbitrarily small prescribed cylinders
for convex approximations of a convex minimizer. -/
theorem convex_min_common_plane_cover (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hs : ∀ j, Model.body (A j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (A j) r)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0))
    (hδ : 0 < δ) (hδ' : δ ≤ r/8) :
    ∃ (I : Finset (frontier K)) (u : frontier K → Model.X n)
      (q : frontier K → ℕ → Model.X n),
      (∀ i : frontier K, Outer K i (u i) ∧ CoversPatch K i (u i) δ ∧
        (∀ j, Outer (A j) (q i j) (u i)) ∧ Tendsto (q i) atTop (𝓝 (i : Model.X n)) ∧
        TendstoUniformlyOn (fun j => tangentHeight (A j) (q i j) (u i))
          (tangentHeight K i (u i)) atTop (ball 0 (r/4)) ∧
        TendstoUniformlyOn (fun j => tangentHeight (A j) i (u i))
          (tangentHeight K i (u i)) atTop (ball 0 (r/8))) ∧
      (∀ x ∈ frontier K, ∃ i ∈ I, dist x (i : Model.X n) < δ/2) ∧
      ∀ᶠ j in atTop,
        (∀ x ∈ frontier (A j), ∃ i ∈ I, dist x (i : Model.X n) < δ) ∧
        ∀ i, dist (q i j) i < δ ∧ CoversPatch (A j) i (u i) δ ∧
          ∀ w ∈ ball (0 : tangentSpace (u i)) δ,
            dist (tangentHeight K i (u i) w) (tangentHeight (A j) i (u i) w) ≤
              2 * hausdorffDist (A j) K := by
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  have hi := fixed_normal_limit_spheres hm.1 hs hi' hc hq hd
  exact common_plane_cover hm.1 hs hr hi hi' hc hq hd hδ hδ'

end Crossing.Contact
end
