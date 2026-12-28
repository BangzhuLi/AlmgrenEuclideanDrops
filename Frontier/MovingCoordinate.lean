import Frontier.MovingChart

/-! The limiting point may also be kept as origin of the affine
tangent plane. All the approximating graphs then live in one fixed
ambient cylinder. -/
open Set Filter Metric
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {n : ℕ} {K S : Set (Model.X n)} {p q u x y : Model.X n} {r c t : ℝ}

private theorem common_plane_one_side (hk : Model.body K) (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : InnerSpheres S r)
    (hp : Outer K p u) (hq : Outer S q u)
    (hp' : x ∈ ball p (r/4)) (hq' : x ∈ ball q (r/4)) :
    fibreLevel K u x - fibreLevel S u x ≤ 2 * hausdorffDist S K := by
  obtain ⟨V,hV,-⟩ := fibre_slopes hk hi hp hr
  obtain ⟨h₁,h₂,h₃⟩ := hV x hp'
  have hS := hs.1.isClosed.frontier_subset (fibre_top hs hi' hq hr hq').2
  obtain ⟨z,hz,hz'⟩ := body_hausdorff_near hk hs hS
  have hn : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro he
    rw [he,inner_zero_left] at h₁
    exact zero_ne_one h₁)
  have hX : inner ℝ (V x) (z - (x - fibreLevel K u x • u)) ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (V x)) (h₃.2.2 z hz)
    rwa [← real_inner_smul_left,smul_inv_smul₀ hn] at h
  have hY : inner ℝ (V x) (x - fibreLevel S u x • u - z) ≤ 2 * hausdorffDist S K :=
    (real_inner_le_norm _ _).trans (mul_le_mul h₂ hz' (norm_nonneg _) (by norm_num))
  simp only [inner_sub_right,real_inner_smul_right,h₁,mul_one] at hX hY
  linarith only [hX,hY]

/-- No displacement error remains when evaluating both heights over
the same affine plane. -/
theorem common_plane_height (hk : Model.body K) (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : InnerSpheres S r)
    (hp : Outer K p u) (hq : Outer S q u) (hpq : dist p q < r/8)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/8)) :
    dist (tangentHeight K p u w) (tangentHeight S p u w) ≤ 2 * hausdorffDist S K := by
  let x := p + (w : Model.X n)
  have hx : dist x p < r/8 := by
    rw [dist_eq_norm,show x-p = (w : Model.X n) by unfold x; abel]
    exact mem_ball_zero_iff.mp hw
  have hp' : x ∈ ball p (r/4) := mem_ball.mpr (by linarith)
  have hq' : x ∈ ball q (r/4) := mem_ball.mpr
    (lt_of_le_of_lt (dist_triangle x p q) (by linarith))
  rw [Real.dist_eq,abs_sub_le_iff]
  refine ⟨common_plane_one_side hk hs hr hi hi' hp hq hp' hq',?_⟩
  rw [hausdorffDist_comm]
  exact common_plane_one_side hs hk hr hi' hi hq hp hq' hp'

theorem common_plane_uniform {A : ℕ → Set (Model.X n)} {b : ℕ → Model.X n}
    (hk : Model.body K) (hs : ∀ j, Model.body (A j))
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : ∀ j, InnerSpheres (A j) r)
    (hp : Outer K p u) (hb : ∀ j, Outer (A j) (b j) u)
    (hd : Tendsto (fun j => hausdorffDist (A j) K) atTop (𝓝 0))
    (ht : Tendsto b atTop (𝓝 p)) :
    TendstoUniformlyOn (fun j => tangentHeight (A j) p u)
      (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/8)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (ball_mem_nhds p (show 0 < r/8 by positivity)),
    hd.eventually (gt_mem_nhds (half_pos hε))] with j hj hd'
  intro w hw
  have hm : dist p (b j) < r/8 := (dist_comm _ _).trans_lt (mem_ball.mp hj)
  exact (common_plane_height hk (hs j) hr hi (hi' j) hp (hb j) hm hw).trans_lt
    (by linarith only [hd'])

private theorem common_plane_lower (hq : Outer S q u) (h : x - t • u ∈ S) :
    fibreLevel S u x ≤ t := by
  refine csInf_le ⟨inner ℝ u (x-q),?_⟩ h
  intro a ha
  have h₁ := hq.2.2 (x - a • u) ha
  rw [show x - a • u - q = x-q-a • u by abel,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hq.2.1,one_pow,mul_one] at h₁
  exact sub_nonpos.mp h₁

theorem chartCoordinate_norm (hu : ‖u‖ = 1) (x : Model.X n) :
    ‖chartCoordinate hu x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (P_contract_sq hu x) (norm_nonneg _)

/-- The exact change of variables from the common plane to the tangent
plane through the moving support point. The horizontal error is a
translation and the vertical error is constant. -/
theorem common_plane_shift (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres S r) (hq : Outer S q u) (hpq : dist p q < r/8)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/8)) :
    let z := w + chartCoordinate hq.2.1 (p-q)
    z ∈ ball (0 : tangentSpace u) (r/4) ∧
    tangentHeight S p u w = tangentHeight S q u z + inner ℝ u (p-q) := by
  intro z
  rw [dist_eq_norm] at hpq
  have hz : z ∈ ball (0 : tangentSpace u) (r/4) := by
    apply mem_ball_zero_iff.mpr
    exact (norm_add_le w _).trans_lt (by
      linarith only [mem_ball_zero_iff.mp hw,chartCoordinate_norm hq.2.1 (p-q),hpq])
  let x := p + (w : Model.X n)
  let y := q + (z : Model.X n)
  let a := inner ℝ u (p-q)
  have hx : x ∈ ball q (r/4) := by
    rw [mem_ball,dist_eq_norm,show x-q = (w : Model.X n) + (p-q) by unfold x; abel]
    refine (norm_add_le _ _).trans_lt ?_
    have hu : ‖(w : Model.X n)‖ < r/8 := mem_ball_zero_iff.mp hw
    linarith only [hu,hpq]
  have hxy : x = y + a • u := by
    change p + (w : Model.X n) = q + ((w : Model.X n) + (p-q-a • u)) + a • u
    abel
  have hX : x - fibreLevel S u x • u ∈ S :=
    hs.1.isClosed.frontier_subset (fibre_top hs hi hq hr hx).2
  have hY : y - fibreLevel S u y • u ∈ S :=
    hs.1.isClosed.frontier_subset (fibre_top hs hi hq hr (tangentHeight_base_mem q hz)).2
  refine ⟨hz,le_antisymm ?_ ?_⟩
  · apply common_plane_lower hq
    change x - (fibreLevel S u y + a) • u ∈ S
    rw [show x - (fibreLevel S u y + a) • u = y - fibreLevel S u y • u by rw [hxy,add_smul]; abel]
    exact hY
  · apply le_sub_iff_add_le.mp
    apply common_plane_lower hq
    change y - (fibreLevel S u x - a) • u ∈ S
    rw [show y - (fibreLevel S u x - a) • u = x - fibreLevel S u x • u by rw [hxy,sub_smul]; abel]
    exact hX

end Crossing.Contact
end
