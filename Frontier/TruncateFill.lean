module

public import Frontier.Replacement
public import Frontier.CutTail
public import Frontier.VolumePatch

@[expose] public section

/-! Bounded competitors at the exact prescribed volume. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

set_option maxHeartbeats 500000 in
/-- Every large-radius requirement can be imposed before fixing the cut.
A local patch of exactly the missing volume is inserted in a region
where the potential is no larger than anywhere in the removed tail. -/
theorem exists_bounded_replacement (hn : 2 ≤ n) (hg : Model.potential g)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hε : 0 < ε) (T : ℝ) :
    ∃ R : ℝ, T < R ∧ ∃ D : Set (Model.X n),
      Replacement g E (E ∩ closedBall 0 R) (E \ closedBall 0 R) D ε := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨ρ,hρ,_,hfill⟩ := exists_small_ball_perimeter_bound hn (half_pos hε)
  obtain ⟨q,hq⟩ := exists_fill_center hn' he.1 hv
  have hc : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hB := isCompact_closedBall q ρ
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hb⟩ := hg.2 M
  obtain ⟨U,hU⟩ := hB.exists_bound_of_continuousOn (continuous_id (X := Model.X n)).continuousOn
  obtain ⟨V,hV⟩ := eventually_atTop.1
    ((outside_volume_tendsto he.1 hv 0).eventually (gt_mem_nhds (hq ρ hρ)))
  obtain ⟨R,h₀,hR,hr,hpos,hshell⟩ := exists_small_ball_shell hn' he.1 (lt_top_iff_ne_top.mpr hv)
    (show 0 < ε/10 by positivity) (max (max T B) (max U V)) 0
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hR
  obtain ⟨ht,hbR⟩ := max_lt_iff.mp hl
  obtain ⟨hUR,hVR⟩ := max_lt_iff.mp hu
  let A := E ∩ closedBall (0 : Model.X n) R
  let C := E \ closedBall (0 : Model.X n) R
  have hsmall : volume C ≤ volume (Eᶜ ∩ closedBall q ρ) := (hV R hVR.le).le
  have hin : E ∩ closedBall q ρ ⊆ A := by
    intro x hx
    exact ⟨hx.1,mem_closedBall_zero_iff.mpr ((hU x hx.2).trans hUR.le)⟩
  obtain ⟨ha,hP⟩ := (ballCut (q := 0) he hr (show 0 ≤ ε/10 by positivity)
    ⟨h₀,hpos,hshell⟩).1
  obtain ⟨D,hd,hsub,hdis,hm,hfin,hp⟩ := exists_volume_patch hn' he.1 ha hin hρ hsmall
    (half_pos hε).le (hfill q A ha)
  refine ⟨R,ht,D,?_,ha.1,he.1.diff measurableSet_closedBall,hd,?_,hdis,hm,
    (isBounded_closedBall.subset inter_subset_right).union (hB.isBounded.subset hsub),
    hfin,?_,M,?_,?_⟩
  · refine Subset.antisymm (union_subset inter_subset_left sdiff_subset) ?_
    intro x hx
    by_cases h : x ∈ closedBall (0 : Model.X n) R
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  · exact disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  · linarith only [hp,hP]
  · intro x hx
    exact (le_abs_self (g x)).trans (by rw [← Real.norm_eq_abs]; exact hM x (hsub hx))
  · intro x hx
    exact hb x (hbR.le.trans (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx.2)))

end Crossing.Contact
end
