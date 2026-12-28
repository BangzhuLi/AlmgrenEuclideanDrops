import Frontier.MovingBoundary
import Frontier.MovingCoordinate

/-! A fixed finite atlas for a converging family. The centers and axes
in the affine cylinders are fixed, as are the radii. -/
open Set Filter Metric
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {n : ℕ} {K S : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
    {p q u : Model.X n} {r c δ : ℝ}

/-- Cylinder description in an affine plane which need not contain q. -/
theorem common_plane_region (hs : Model.body S) (hr : 0 < r)
    (hi : InnerSpheres S r) (hq : Outer S q u) (hpq : dist p q < r/8)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/8))
    {t : ℝ} (ht : t < r/4) :
    let z := p + (w : Model.X n) - t • u
    (z ∈ S ↔ tangentHeight S p u w ≤ t) ∧
    (z ∈ interior S ↔ tangentHeight S p u w < t) ∧
    (z ∈ frontier S ↔ tangentHeight S p u w = t) := by
  have hx : dist (p + (w : Model.X n)) p < r/8 := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hw
  apply fibre_region hs hi hq hr _ ht
  exact mem_ball.mpr ((dist_triangle _ p _).trans_lt (by linarith))

/-- In this fixed plane every sufficiently close boundary point is
realized by the height function, and conversely every point on the
small graph lies on the boundary. -/
theorem common_plane_chart (hs : Model.body S) (hr : 0 < r)
    (hi : InnerSpheres S r) (hq : Outer S q u) (hpq : dist p q < r/8)
    (hδ : δ ≤ r/8) :
    (∀ w ∈ ball (0 : tangentSpace u) δ, chartSurface S p u w ∈ frontier S) ∧
    ∀ x ∈ frontier S, dist x p < δ → ∃ w ∈ ball (0 : tangentSpace u) δ,
      chartSurface S p u w = x := by
  constructor
  · intro w hw
    have hx : dist (p + (w : Model.X n)) p < δ := by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hw
    exact (fibre_top (x := p + (w : Model.X n)) hs hi hq hr (mem_ball.mpr
      ((dist_triangle _ p _).trans_lt (by linarith)))).2
  intro x hx hnear
  let w := chartCoordinate hq.2.1 (x-p)
  let t := -inner ℝ u (x-p)
  rw [dist_eq_norm] at hnear
  have hw : w ∈ ball (0 : tangentSpace u) δ :=
    mem_ball_zero_iff.mpr ((chartCoordinate_norm hq.2.1 _).trans_lt hnear)
  have ht : t < r/4 := by
    have h := abs_real_inner_le_norm u (x-p)
    rw [hq.2.1,one_mul] at h
    exact (neg_le_abs _).trans_lt (by linarith)
  have he : p + (w : Model.X n) - t • u = x := by
    change p + (x-p-inner ℝ u (x-p) • u) - (-inner ℝ u (x-p)) • u = x
    rw [neg_smul]; abel
  have h := (common_plane_region hs hr hi hq hpq
    (ball_subset_ball hδ hw) ht).2.2.mp (by rw [he]; exact hx)
  refine ⟨w,hw,?_⟩
  change p + (w : Model.X n) - tangentHeight S p u w • u = x
  rwa [h]

/-- A graph chart covers the entire small patch and lies in the boundary. -/
def CoversPatch (S : Set (Model.X n)) (p u : Model.X n) (δ : ℝ) : Prop :=
  (∀ w ∈ ball (0 : tangentSpace u) δ, chartSurface S p u w ∈ frontier S) ∧
    ∀ x ∈ frontier S, dist x p < δ → ∃ w ∈ ball (0 : tangentSpace u) δ,
      chartSurface S p u w = x

/-- A finite atlas in genuinely fixed planes. The graph estimates are
uniform both in the chart and over its whole tangent ball, with no
subsequence extraction. -/
theorem common_plane_cover (hk : Model.body K) (hs : ∀ j, Model.body (A j))
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : ∀ j, InnerSpheres (A j) r)
    (hc : 0 < c) (hquad : QuadraticSupport K c)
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
  choose u hu using fun i : frontier K =>
    frontier_outer hk.1.isClosed hk.2.1 hk.2.2 i.property
  choose q hq ht hf using fun i => fixed_normal_charts hk hs hr hi hi' hc hquad hd (hu i)
  obtain ⟨I,hI,hI'⟩ := fixed_normal_cover hk hs hc hquad hd hδ
  refine ⟨I,u,q,?_,hI,?_⟩
  · intro i
    have h : dist (i : Model.X n) i < r/8 := by rw [dist_self]; positivity
    exact ⟨hu i,common_plane_chart hk hr hi (hu i) h hδ',hq i,ht i,hf i,
      common_plane_uniform hk hs hr hi hi' (hu i) (hq i) hd (ht i)⟩
  filter_upwards [hI',fixed_normal_close hk hs hc hquad hd hδ] with j hj hj'
  refine ⟨hj,fun i => ?_⟩
  have he := hj' _ _ _ (hu i) (hq i j)
  have hp : dist (i : Model.X n) (q i j) < r/8 :=
    (dist_comm _ _).trans_lt (he.trans_le hδ')
  exact ⟨he,common_plane_chart (hs j) hr (hi' j) (hq i j) hp hδ',
    fun _ hw => common_plane_height hk (hs j) hr hi (hi' j) (hu i) (hq i j) hp
      (ball_subset_ball hδ' hw)⟩

end Crossing.Contact
end
