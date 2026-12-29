module

public import Frontier.DisplacementPropagation
public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Ultrafilter

@[expose] public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {F : Set (Model.X n)} {D : ℕ → Model.X n → Model.X n}
    {x y : Model.X n} {r M : ℝ} {κ : Model.X n → ℝ}

/-- Fix the radius first and send the approximation index to infinity.
The outer limit then sends the radius down to zero. -/
def displacementFilter : Filter (ℝ × ℕ) := (𝓝[>] (0 : ℝ)).curry atTop

instance displacementFilter_neBot : NeBot displacementFilter := by
  rw [← frequently_true_iff_neBot, displacementFilter, frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (Eventually.of_forall fun _ => trivial).frequently).frequently

theorem displacement_radius_tendsto :
    Tendsto Prod.fst displacementFilter (𝓝[>] (0 : ℝ)) :=
  tendsto_fst.mono_left curry_le_prod

theorem displacement_index_tendsto :
    Tendsto Prod.snd displacementFilter (atTop : Filter ℕ) :=
  tendsto_snd.mono_left curry_le_prod

theorem exists_displacement_kernel_family (n : ℕ) :
    ∃ k : ℝ → Model.X n → ℝ, ∀ r : ℝ, 0 < r → ContDiff ℝ 1 (k r) ∧
      tsupport (k r) ⊆ closedBall 0 r ∧ (∀ z, 0 ≤ k r z) ∧ ∫ z, k r z = 1 := by
  have h (r : ℝ) : ∃ κ : Model.X n → ℝ, 0 < r → ContDiff ℝ 1 κ ∧
      tsupport κ ⊆ closedBall 0 r ∧ (∀ z, 0 ≤ κ z) ∧ ∫ z, κ z = 1 := by
    by_cases hr : 0 < r
    · obtain ⟨κ,hκ⟩ := exists_displacement_kernel n hr
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose k hk using h
  exact ⟨k,hk⟩

theorem displacement_kernel_integral (hx : closedBall x r ⊆ F)
    (hk : ContDiff ℝ 1 κ) (hs : tsupport κ ⊆ closedBall 0 r) (hm : ∫ z, κ z = 1) :
    IntegrableOn (fun z => κ (z-x)) F volume ∧ (∫ z in F, κ (z-x)) = 1 := by
  have hsub : Function.support (fun z => κ (z-x)) ⊆ closedBall x r := by
    intro z hz
    have hz' : z-x ∈ tsupport κ := subset_closure hz
    simpa [mem_closedBall,dist_eq_norm] using hs hz'
  have hc : HasCompactSupport (fun z => κ (z-x)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsub
  have hzero (z) (hz : z ∉ F) : κ (z-x) = 0 := by
    by_contra h
    exact hz (hx (hsub h))
  refine ⟨((hk.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (μ := volume) hc).integrableOn, ?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans
    ((integral_sub_right_eq_self κ x).trans hm)

theorem displacement_average_norm_le {d : Model.X n → Model.X n}
    (hx : closedBall x r ⊆ F) (hb : ∀ᵐ z ∂volume.restrict F, ‖d z‖ ≤ M)
    (hk : ContDiff ℝ 1 κ) (hs : tsupport κ ⊆ closedBall 0 r)
    (hn : ∀ z, 0 ≤ κ z) (hm : ∫ z, κ z = 1) : ‖displacementAverage F d κ x‖ ≤ M := by
  obtain ⟨hi,h1⟩ := displacement_kernel_integral hx hk hs hm
  refine (norm_integral_le_of_norm_le (hi.mul_const M) ?_).trans_eq ?_
  · filter_upwards [hb] with z hz
    rw [norm_smul, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_left hz (hn _)
  · rw [integral_mul_const,h1,one_mul]

variable {k : ℝ → Model.X n → ℝ}

theorem displacement_average_curry (hc : Convex ℝ F)
    (hi : ∀ j, IntegrableOn (D j) F volume) (hw : LocalWeakDisplacement F D)
    (hx : x ∈ interior F) (hy : y ∈ interior F)
    (hk : ∀ r : ℝ, 0 < r → ContDiff ℝ 1 (k r) ∧ tsupport (k r) ⊆ closedBall 0 r) :
    Tendsto (fun a : ℝ × ℕ => displacementAverage F (D a.2) (k a.1) x -
      displacementAverage F (D a.2) (k a.1) y) displacementFilter (𝓝 0) := by
  apply Tendsto.curry (f := fun r j => displacementAverage F (D j) (k r) x -
    displacementAverage F (D j) (k r) y)
  filter_upwards [displacement_average_tendsto hc hi hw hx hy, self_mem_nhdsWithin] with r ht hr
  exact ht (k r) (hk r hr).1 (hk r hr).2

/-- One refining ultrafilter works simultaneously for all interior
centres, even though the admissible radii are allowed to depend on them. -/
theorem displacement_average_ultrafilter (hc : Convex ℝ F) (hint : (interior F).Nonempty)
    (hi : ∀ j, IntegrableOn (D j) F volume) (hw : LocalWeakDisplacement F D)
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict F, ‖D j z‖ ≤ M)
    (hk : ∀ r : ℝ, 0 < r → ContDiff ℝ 1 (k r) ∧ tsupport (k r) ⊆ closedBall 0 r ∧
      (∀ z, 0 ≤ k r z) ∧ ∫ z, k r z = 1) :
    ∃ a : Model.X n, ‖a‖ ≤ M ∧ ∃ U : Ultrafilter (ℝ × ℕ), (U : Filter (ℝ × ℕ)) ≤ displacementFilter ∧
      ∀ x ∈ interior F, Tendsto (fun t => displacementAverage F (D t.2) (k t.1) x)
        (U : Filter (ℝ × ℕ)) (𝓝 a) := by
  obtain ⟨x,hx⟩ := hint
  let A := fun z (t : ℝ × ℕ) => displacementAverage F (D t.2) (k t.1) z
  obtain ⟨s,hs,hx'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hbound : ∀ᶠ t in displacementFilter, A x t ∈ closedBall (0 : Model.X n) M := by
    rw [displacementFilter,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr hr'
    apply Eventually.of_forall
    intro j
    obtain ⟨hd,hsup,hn,hm⟩ := hk r hr
    rw [mem_closedBall, dist_zero_right]
    exact displacement_average_norm_le ((closedBall_subset_ball hr').trans hx') (hb j) hd hsup hn hm
  obtain ⟨a,ha,hcl⟩ := (isCompact_closedBall (0 : Model.X n) M).exists_mapClusterPt
    (f := displacementFilter) (u := A x) (le_principal_iff.mpr hbound)
  obtain ⟨U,hU,hxU⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  rw [mem_closedBall,dist_zero_right] at ha
  refine ⟨a,ha,U,hU,?_⟩
  intro z hz
  have hd : Tendsto (fun t => A z t - A x t) displacementFilter (𝓝 0) :=
    displacement_average_curry hc hi hw hz hx (k := k)
      (fun r hr => ⟨(hk r hr).1,(hk r hr).2.1⟩)
  simpa only [sub_add_cancel,zero_add] using (hd.mono_left hU).add hxU

theorem displacement_average_cluster (hc : Convex ℝ F) (hint : (interior F).Nonempty)
    (hi : ∀ j, IntegrableOn (D j) F volume) (hw : LocalWeakDisplacement F D)
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict F, ‖D j z‖ ≤ M)
    (hk : ∀ r : ℝ, 0 < r → ContDiff ℝ 1 (k r) ∧ tsupport (k r) ⊆ closedBall 0 r ∧
      (∀ z, 0 ≤ k r z) ∧ ∫ z, k r z = 1) :
    ∃ a : Model.X n, ‖a‖ ≤ M ∧ ∀ x ∈ interior F,
      MapClusterPt a displacementFilter (fun t => displacementAverage F (D t.2) (k t.1) x) := by
  obtain ⟨a,ha,U,hU,ht⟩ := displacement_average_ultrafilter hc hint hi hw hb hk
  exact ⟨a,ha,fun x hx => mapClusterPt_iff_ultrafilter.mpr ⟨U,hU,ht x hx⟩⟩

end Crossing.Contact
end
