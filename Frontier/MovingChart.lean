import Frontier.MovingHeight

/-! Local graph convergence over a fixed tangent hyperplane, in the
normal direction of an arbitrary point of the limiting body. -/
open Set Filter Metric
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
    {p u : Model.X n} {q : ℕ → Model.X n} {r c : ℝ}

/-- Every choice of support points in one direction tends to the support
point of the limit body. No strict convexity of the sequence is needed. -/
theorem fixed_normal_tendsto (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hp : Outer K p u) (hq : ∀ j, Outer (S j) (q j) u)
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun j => fixed_normal_dist hk (hs j) hp (hq j) hc hquad) ?_
  simpa using hd.add (((hd.const_mul 2).div_const c).sqrt)

/-- The height functions converge uniformly on the common open tangent ball. -/
theorem fixed_normal_uniform (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hp : Outer K p u) (hq : ∀ j, Outer (S j) (q j) u)
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (ht : Tendsto q atTop (𝓝 p)) :
    TendstoUniformlyOn (fun j => tangentHeight (S j) (q j) u)
      (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/4)) := by
  have hlim : Tendsto (fun j => 2 * (hausdorffDist (S j) K + dist (q j) p))
      atTop (𝓝 0) := by
    simpa using (hd.add (tendsto_iff_dist_tendsto_zero.mp ht)).const_mul 2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
  intro w hw
  rw [dist_comm]
  exact lt_of_le_of_lt (fixed_normal_height hk (hs j) hr hi (hi' j) hp (hq j) hw) hj

theorem fixed_normal_charts (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hp : Outer K p u) :
    ∃ q : ℕ → Model.X n, (∀ j, Outer (S j) (q j) u) ∧ Tendsto q atTop (𝓝 p) ∧
      TendstoUniformlyOn (fun j => tangentHeight (S j) (q j) u)
        (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/4)) := by
  choose q hq using fun j => outer_in_direction (hs j) hp.2.1
  have ht := fixed_normal_tendsto hk hs hp hq hc hquad hd
  exact ⟨q,hq,ht,fixed_normal_uniform hk hs hp hq hr hi hi' hd ht⟩

end Crossing.Contact
end
