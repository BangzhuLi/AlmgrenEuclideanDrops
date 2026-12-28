import Frontier.MovingCoordinate
import Frontier.GraphInterior

/-! A vanishing translation of a locally uniformly convergent field
preserves convergence on smaller balls. This transfers first and
second derivatives of the moving tangent graphs to fixed planes. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

theorem uniform_of_small_translation {T Y : Type*} [NormedAddCommGroup T]
    [ProperSpace T] [PseudoMetricSpace Y] {r : ℝ} (hr : 0 < r)
    {a : ℕ → T} {F G : ℕ → T → Y} {f : T → Y}
    (hf : ContinuousOn f (ball 0 (r/4))) (ha : Tendsto a atTop (𝓝 0))
    (hF : TendstoUniformlyOn F f atTop (ball 0 (r/5)))
    (hG : ∀ᶠ j in atTop, ∀ w ∈ ball (0 : T) (r/8), G j w = F j (w + a j)) :
    TendstoUniformlyOn G f atTop (ball 0 (r/8)) := by
  have hu := (isCompact_closedBall (0 : T) (r/5)).uniformContinuousOn_of_continuous
    (hf.mono (closedBall_subset_ball (by linarith)))
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  have hsmall := ha.eventually
    (ball_mem_nhds 0 (show 0 < min δ (r/20) by positivity))
  filter_upwards [hG,hF _ (half_pos hε),hsmall] with j hj hj' h
  intro w hw
  rw [hj w hw]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp h)
  have hw' : w ∈ ball (0 : T) (r/5) := ball_subset_ball (by linarith) hw
  have hz : w + a j ∈ ball (0 : T) (r/5) := by
    apply mem_ball_zero_iff.mpr
    exact (norm_add_le _ _).trans_lt (by linarith only [mem_ball_zero_iff.mp hw,h₂,hr])
  have hnear : dist w (w + a j) < δ := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact h₁
  have h₃ := hmod _ (ball_subset_closedBall hw') _ (ball_subset_closedBall hz) hnear
  exact (dist_triangle _ (f (w+a j)) _).trans_lt
    (by linarith only [h₃,hj' _ hz])

variable {n : ℕ} {K S : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
    {p q u : Model.X n} {b : ℕ → Model.X n} {r : ℝ}

theorem common_plane_gradient (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres S r) (hq : Outer S q u) (hpq : dist p q < r/8)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/8)) :
    gradient (tangentHeight S p u) w =
      gradient (tangentHeight S q u) (w + chartCoordinate hq.2.1 (p-q)) := by
  have he : tangentHeight S p u =ᶠ[𝓝 w]
      (fun z => tangentHeight S q u (z + chartCoordinate hq.2.1 (p-q)) +
        inner ℝ u (p-q)) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (common_plane_shift hs hr hi hq hpq hz).2
  unfold gradient
  rw [he.fderiv_eq, fderiv_add_const (f := fun z => tangentHeight S q u (z + chartCoordinate hq.2.1 (p-q))), fderiv_comp_add_right]

theorem common_plane_hessian (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres S r) (hq : Outer S q u) (hpq : dist p q < r/8)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/8)) :
    fderiv ℝ (gradient (tangentHeight S p u)) w =
      fderiv ℝ (gradient (tangentHeight S q u)) (w + chartCoordinate hq.2.1 (p-q)) := by
  have he : gradient (tangentHeight S p u) =ᶠ[𝓝 w]
      (fun z => gradient (tangentHeight S q u) (z + chartCoordinate hq.2.1 (p-q))) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact common_plane_gradient hs hr hi hq hpq hz
  rw [he.fderiv_eq,fderiv_comp_add_right]

set_option backward.isDefEq.respectTransparency false in
theorem common_plane_derivatives (hs : ∀ j, Model.body (A j))
    (hr : 0 < r) (hi : ∀ j, InnerSpheres (A j) r)
    (hb : ∀ j, Outer (A j) (b j) u) (ht : Tendsto b atTop (𝓝 p))
    (hC : ContDiffOn ℝ 1 (gradient (tangentHeight K p u)) (ball 0 (r/4)))
    (h₁ : TendstoUniformlyOn (fun j => gradient (tangentHeight (A j) (b j) u))
      (gradient (tangentHeight K p u)) atTop (ball 0 (r/5)))
    (h₂ : TendstoUniformlyOn (fun j => fderiv ℝ (gradient (tangentHeight (A j) (b j) u)))
      (fderiv ℝ (gradient (tangentHeight K p u))) atTop (ball 0 (r/5))) :
    TendstoUniformlyOn (fun j => gradient (tangentHeight (A j) p u))
      (gradient (tangentHeight K p u)) atTop (ball 0 (r/8)) ∧
    TendstoUniformlyOn (fun j => fderiv ℝ (gradient (tangentHeight (A j) p u)))
      (fderiv ℝ (gradient (tangentHeight K p u))) atTop (ball 0 (r/8)) := by
  let a := fun j => chartCoordinate (hb j).2.1 (p - b j)
  have ha : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp ht)
    intro j
    rw [dist_zero_right,dist_comm,dist_eq_norm]
    exact chartCoordinate_norm (hb j).2.1 _
  have hm : ∀ᶠ j in atTop, dist p (b j) < r/8 :=
    (ht.eventually (ball_mem_nhds p (show 0 < r/8 by positivity))).mono fun j hj =>
      (dist_comm _ _).trans_lt (mem_ball.mp hj)
  refine ⟨uniform_of_small_translation hr hC.continuousOn ha h₁ ?_,
    uniform_of_small_translation (Y := tangentSpace u →L[ℝ] tangentSpace u)
      hr (hC.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl) ha h₂ ?_⟩
  · filter_upwards [hm] with j hj
    exact fun _ hw => common_plane_gradient (hs j) hr (hi j) (hb j) hj hw
  · filter_upwards [hm] with j hj
    exact fun _ hw => common_plane_hessian (hs j) hr (hi j) (hb j) hj hw

end Crossing.Contact
end
