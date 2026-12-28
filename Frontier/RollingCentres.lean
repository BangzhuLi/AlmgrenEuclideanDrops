import Frontier.VariationBody

/-! The centres of all admissible closed balls give the required
compact convex summand. It need not have nonempty interior. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- The erosion by a closed ball, defined without a choice of normal. -/
def rollingCentres (K : Set (Model.X n)) (r : ℝ) :=
  {c : Model.X n | ∀ y ∈ closedBall (0 : Model.X n) r, c + y ∈ K}

theorem rollingCentres_compact (hk : IsCompact K) (hr : 0 ≤ r) :
    IsCompact (rollingCentres K r) := by
  apply hk.of_isClosed_subset
  · have h : rollingCentres K r =
        ⋂ y ∈ closedBall (0 : Model.X n) r, (fun c => c+y) ⁻¹' K := by
      ext x
      simp only [rollingCentres,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [h]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      hk.isClosed.preimage (continuous_id.add continuous_const)
  intro x hx
  simpa using hx 0 (mem_closedBall_self hr)

theorem rollingCentres_convex (hk : Convex ℝ K) :
    Convex ℝ (rollingCentres K r) := by
  intro x hx y hy a b ha hb hab z hz
  have h := hk (hx z hz) (hy z hz) ha hb hab
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h

/-- This is an ordinary equality of closed sets, including all
boundary points. The summand may in particular be a singleton. -/
theorem minkowski_of_inner_spheres (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) :
    (rollingCentres K r).Nonempty ∧ IsCompact (rollingCentres K r) ∧
      Convex ℝ (rollingCentres K r) ∧
      K = rollingCentres K r + closedBall (0 : Model.X n) r := by
  have hc := rollingCentres_convex (r := r) hk.2.1
  have hsub : frontier K ⊆ rollingCentres K r + closedBall (0 : Model.X n) r := by
    intro p hp
    obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hp
    refine Set.mem_add.mpr ⟨p - r • u,?_,r • u,?_,sub_add_cancel _ _⟩
    · intro y hy
      apply hs p u hu
      simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu.2.1,mul_one]
  have heq : K = rollingCentres K r + closedBall (0 : Model.X n) r := by
    apply Subset.antisymm
    · exact (body_convexHull_frontier hn hk).symm.subset.trans
        (convexHull_min hsub (hc.add (convex_closedBall _ _)))
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
    exact hx y hy
  refine ⟨?_,rollingCentres_compact hk.1 hr.le,hc,heq⟩
  obtain ⟨p,hp⟩ := hk.2.2.mono interior_subset
  obtain ⟨x,hx,_⟩ := Set.mem_add.mp (heq.subset hp)
  exact ⟨x,hx⟩

end Crossing.Contact
end
