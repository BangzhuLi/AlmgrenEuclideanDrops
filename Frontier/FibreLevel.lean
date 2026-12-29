module

public import Frontier.RollingNormal

@[expose] public section

/-! A local defining function from a single interior sphere. The signed
height is defined on the ambient space so that the normal formula uses the
same space as Model.stationary. Only its values near the contact are used. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

/-- Signed distance to the top of the fibre, measured parallel to u. -/
def fibreLevel (K : Set (Model.X n)) (u x : Model.X n) : ℝ :=
  sInf {t : ℝ | x - t • u ∈ K}

private theorem fibre_base_interior (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) (hx : x ∈ ball p (r/4)) : x - (r/4) • u ∈ interior K := by
  apply interior_maximal (ball_subset_closedBall.trans (h p u hp)) isOpen_ball
  rw [mem_ball,dist_eq_norm]
  rw [mem_ball,dist_eq_norm] at hx
  have he : x - (r/4) • u - (p - r • u) = (x-p) + (r - r/4) • u := by
    rw [sub_smul]
    abel
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r-r/4),hp.2.1]
  linarith

private theorem fibre_above (hp : Outer K p u) (hy : x - t • u ∈ K) :
    inner ℝ u (x-p) ≤ t := by
  have h := hp.2.2 _ hy
  rw [show x - t • u - p = (x-p) - t • u by abel,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hp.2.1] at h
  linarith

private theorem fibre_lower (hp : Outer K p u) (hy : x - t • u ∈ K) :
    fibreLevel K u x ≤ t :=
  csInf_le ⟨inner ℝ u (x-p),fun _ hb => fibre_above hp hb⟩ hy

private theorem fibre_lower_strict (hp : Outer K p u) (hy : x - t • u ∈ interior K) :
    fibreLevel K u x < t := by
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have h : x - (t-d/2) • u ∈ K := by
    apply hb
    rw [mem_ball,dist_eq_norm,show x - (t-d/2) • u - (x-t • u) = (d/2) • u by
      rw [sub_smul]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hd),hp.2.1]
    linarith
  exact (fibre_lower hp h).trans_lt (by linarith)

theorem fibre_top (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) (hx : x ∈ ball p (r/4)) :
    |fibreLevel K u x| < r/4 ∧ x - fibreLevel K u x • u ∈ frontier K := by
  have hb := fibre_base_interior h hp hr hx
  have hc : IsClosed {s : ℝ | x - s • u ∈ K} :=
    hk.1.isClosed.preimage (show Continuous (fun s : ℝ => x - s • u) by fun_prop)
  have hy : x - fibreLevel K u x • u ∈ K :=
    hc.csInf_mem ⟨r/4,show x - (r/4) • u ∈ K from interior_subset hb⟩ ⟨inner ℝ u (x-p),fun _ ha => fibre_above hp ha⟩
  rw [hk.1.isClosed.frontier_eq]
  refine ⟨abs_lt.mpr ⟨?_,fibre_lower_strict hp hb⟩,hy,fun hi => (fibre_lower_strict hp hi).false⟩
  have hl := real_inner_le_norm u (p-x)
  rw [hp.2.1,one_mul,norm_sub_rev,← neg_sub x p,inner_neg_right] at hl
  rw [mem_ball,dist_eq_norm] at hx
  linarith only [hl,hx,fibre_above hp hy]

theorem fibre_region (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) (hx : x ∈ ball p (r/4)) (ht : t < r/4) :
    (x - t • u ∈ K ↔ fibreLevel K u x ≤ t) ∧
    (x - t • u ∈ interior K ↔ fibreLevel K u x < t) ∧
    (x - t • u ∈ frontier K ↔ fibreLevel K u x = t) := by
  obtain ⟨_,hy⟩ := fibre_top hk h hp hr hx
  rw [hk.1.isClosed.frontier_eq] at hy
  have hi : x - t • u ∈ interior K ↔ fibreLevel K u x < t := by
    refine ⟨fibre_lower_strict hp,fun hlt => ?_⟩
    apply hk.2.1.openSegment_interior_closure_subset_interior (fibre_base_interior h hp hr hx)
      (subset_closure hy.1)
    rw [openSegment_eq_image']
    let f := fibreLevel K u x
    have hd : 0 < r/4 - f := sub_pos.mpr (hlt.trans ht)
    refine ⟨(r/4-t)/(r/4-f),⟨div_pos (sub_pos.mpr ht) hd,
      (div_lt_one hd).mpr (sub_lt_sub_left hlt _)⟩,?_⟩
    change x - (r/4) • u + _ • (x - f • u - (x - (r/4) • u)) = _
    rw [show x - f • u - (x - (r/4) • u) = (r/4-f) • u by rw [sub_smul]; abel,
      smul_smul,div_mul_cancel₀ _ hd.ne',sub_smul]
    abel
  have hmem : x - t • u ∈ K ↔ fibreLevel K u x ≤ t := by
    refine ⟨fibre_lower hp,fun hle => ?_⟩
    rcases hle.eq_or_lt with he|he
    · rw [← he]; exact hy.1
    exact interior_subset (hi.mpr he)
  refine ⟨hmem,hi,?_⟩
  rw [hk.1.isClosed.frontier_eq,Set.mem_sdiff,hmem,hi,not_lt,le_antisymm_iff]

end Crossing.Contact
end
