import Frontier.TangentGraphEuler
import Frontier.ChordBall
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Quantitative control of a moving body in a fixed normal direction.
Only the limit body needs a quadratic support bound. -/
open Set Filter Metric
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {n : ℕ} {K S : Set (Model.X n)} {p q u : Model.X n} {r c : ℝ}

theorem outer_in_direction (hs : Model.body S) (hu : ‖u‖ = 1) :
    ∃ q, Outer S q u := by
  obtain ⟨q,hq,_,hm⟩ := bodySupport_max hs u
  refine ⟨q,hq,hu,fun x hx => ?_⟩
  rw [inner_sub_right]
  exact sub_nonpos.mpr (hm x hx)

theorem body_hausdorff_near (hk : Model.body K) (hs : Model.body S)
    (hq : q ∈ S) : ∃ y ∈ K, ‖q-y‖ ≤ hausdorffDist S K := by
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hs.2.2.mono interior_subset) (hk.2.2.mono interior_subset)
    hs.1.isBounded hk.1.isBounded
  obtain ⟨y,hy,he⟩ := hk.1.exists_infDist_eq_dist (hk.2.2.mono interior_subset) q
  exact ⟨y,hy,by rw [← dist_eq_norm,← he]; exact infDist_le_hausdorffDist_of_mem hq ht⟩

theorem fixed_normal_dist (hk : Model.body K) (hs : Model.body S)
    (hp : Outer K p u) (hq : Outer S q u) (hc : 0 < c) (hquad : QuadraticSupport K c) :
    dist q p ≤ hausdorffDist S K + Real.sqrt (2 * hausdorffDist S K / c) := by
  obtain ⟨y,hy,hy'⟩ := body_hausdorff_near hk hs hq.1
  obtain ⟨z,hz,hz'⟩ := body_hausdorff_near hs hk hp.1
  rw [hausdorffDist_comm] at hz'
  have h₁ : inner ℝ u (p-z) ≤ hausdorffDist S K := by
    refine (real_inner_le_norm _ _).trans ?_
    rwa [hp.2.1,one_mul]
  have h₂ : inner ℝ u (q-y) ≤ hausdorffDist S K := by
    refine (real_inner_le_norm _ _).trans ?_
    rwa [hp.2.1,one_mul]
  have h₃ := hq.2.2 z hz
  have h₄ := hquad p u hp y hy
  have h₅ : ‖y-p‖ ^ 2 ≤ 2 * hausdorffDist S K / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    rw [inner_sub_right] at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]
  refine (dist_triangle q y p).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  exact add_le_add hy' (Real.le_sqrt_of_sq_le h₅)

private theorem height_one_side (hk : Model.body K) (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : InnerSpheres S r)
    (hp : Outer K p u) (hq : Outer S q u)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    tangentHeight K p u w - tangentHeight S q u w ≤
      2 * (hausdorffDist S K + dist q p) := by
  let y := p + (w : Model.X n)
  let z := q + (w : Model.X n)
  let a := fibreLevel K u y
  let b := fibreLevel S u z
  obtain ⟨V,hV,-⟩ := fibre_slopes hk hi hp hr
  obtain ⟨h₁,h₂,h₃⟩ := hV y (tangentHeight_base_mem p hw)
  have hz : z - b • u ∈ S := hs.1.isClosed.frontier_subset
    (fibre_top hs hi' hq hr (tangentHeight_base_mem q hw)).2
  obtain ⟨x,hx,hx'⟩ := body_hausdorff_near hk hs hz
  have hn : ‖V y‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro he
    rw [he,inner_zero_left] at h₁
    exact zero_ne_one h₁)
  have hX : inner ℝ (V y) (x - (y - a • u)) ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (V y)) (h₃.2.2 x hx)
    rwa [← real_inner_smul_left,smul_inv_smul₀ hn] at h
  have hY : inner ℝ (V y) (z - b • u - x) ≤ 2 * hausdorffDist S K :=
    (real_inner_le_norm _ _).trans (mul_le_mul h₂ hx' (norm_nonneg _) (by norm_num))
  have hZ : inner ℝ (V y) (y-z) ≤ 2 * dist q p := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul h₂ ?_ (norm_nonneg _) (by norm_num))
    rw [dist_eq_norm,show y-z = p-q by unfold y z; abel,norm_sub_rev]
  change a - b ≤ _
  simp only [inner_sub_right,real_inner_smul_right,h₁,mul_one] at hX hY hZ
  linarith only [hX,hY,hZ]

/-- Uniform estimate on the entire fixed tangent ball. -/
theorem fixed_normal_height (hk : Model.body K) (hs : Model.body S)
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : InnerSpheres S r)
    (hp : Outer K p u) (hq : Outer S q u)
    {w : tangentSpace u} (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    dist (tangentHeight S q u w) (tangentHeight K p u w) ≤
      2 * (hausdorffDist S K + dist q p) := by
  rw [Real.dist_eq,abs_sub_le_iff]
  refine ⟨?_,height_one_side hk hs hr hi hi' hp hq hw⟩
  rw [hausdorffDist_comm,dist_comm q p]
  exact height_one_side hs hk hr hi' hi hq hp hw

end Crossing.Contact
end
