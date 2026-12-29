module

public import Frontier.DisplacementCluster
public import Frontier.SignedSupport

@[expose] public section

/-! From averaged displacement to a single translation taking the entire
fixed convex target into the limiting source. -/
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {F K : Set (Model.X n)} {D : ℕ → Model.X n → Model.X n}
    {x : Model.X n} {r M e : ℝ} {κ : Model.X n → ℝ} {η : ℕ → ℝ}

/-- A half-space estimate for the translated average. The radius error
comes solely from replacing the integration point by the kernel centre.
The support bound need only hold almost everywhere. -/
theorem signedSupport_displacement_average_le (hn : 1 ≤ n) (hK : Model.body K)
    {d : Model.X n → Model.X n} (hi : IntegrableOn d F volume)
    (hs : ∀ᵐ z ∂volume.restrict F, signedSupport K (z + d z) ≤ e)
    (hx : closedBall x r ⊆ F) (hk : ContDiff ℝ 1 κ) (ht : tsupport κ ⊆ closedBall 0 r)
    (hpos : ∀ z, 0 ≤ κ z) (hm : ∫ z, κ z = 1) :
    signedSupport K (x + displacementAverage F d κ x) ≤ e + r := by
  obtain ⟨u,hu,heq⟩ := signedSupport_max hn hK (x + displacementAverage F d κ x)
  let b := e + r + bodySupport K u - inner ℝ u x
  obtain ⟨hiκ,h1⟩ := displacement_kernel_integral hx hk ht hm
  have hcs : HasCompactSupport κ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (subset_closure.trans ht)
  obtain ⟨C,hC⟩ := hcs.exists_bound_of_continuous hk.continuous
  have hi' : Integrable d (volume.restrict F) := hi
  have hI : Integrable (fun z => κ (z-x) • d z) (volume.restrict F) :=
    hi'.bdd_smul C (hk.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC (z-x))
  let A := innerSL ℝ u
  have hb : A (displacementAverage F d κ x) ≤ b := by
    unfold displacementAverage
    rw [← A.integral_comp_comm hI]
    refine (integral_mono_ae (A.integrable_comp hI) (hiκ.mul_const b) ?_).trans_eq ?_
    · filter_upwards [hs] with z hz
      change A (κ (z-x) • d z) ≤ κ (z-x) * b
      rw [map_smul, smul_eq_mul]
      by_cases hz' : κ (z-x) = 0
      · simp [hz']
      refine mul_le_mul_of_nonneg_left ?_ (hpos _)
      have hz'' : z-x ∈ tsupport κ := subset_closure hz'
      have hdist := mem_closedBall.mp (ht hz'')
      rw [dist_zero_right,norm_sub_rev] at hdist
      have herr := real_inner_le_norm u (x-z)
      rw [hu,one_mul,inner_sub_right] at herr
      have hsub := (le_signedSupport hK hu (z + d z)).trans hz
      rw [inner_add_right] at hsub
      change inner ℝ u (d z) ≤ e + r + bodySupport K u - inner ℝ u x
      linarith only [hsub,herr,hdist]
    · rw [integral_mul_const,h1,one_mul]
  rw [heq,inner_add_right]
  change inner ℝ u (displacementAverage F d κ x) ≤ e + r + bodySupport K u - inner ℝ u x at hb
  linarith only [hb]

/-- A single displacement works at every point of the target. Equal
volume is not needed for the inclusion. -/
theorem exists_displacement_inclusion (hn : 1 ≤ n) (hF : Model.body F) (hK : Model.body K)
    (hi : ∀ j, IntegrableOn (D j) F volume) (hw : LocalWeakDisplacement F D)
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict F, ‖D j z‖ ≤ M)
    (hη : Tendsto η atTop (𝓝 0))
    (hs : ∀ j, ∀ᵐ z ∂volume.restrict F, signedSupport K (z + D j z) ≤ η j) :
    ∃ a : Model.X n, ∀ x ∈ F, x + a ∈ K := by
  obtain ⟨k,hk⟩ := exists_displacement_kernel_family n
  obtain ⟨a,_,U,hU,hlim⟩ :=
    displacement_average_ultrafilter hF.2.1 hF.2.2 hi hw hb hk
  have hrad := displacement_radius_tendsto.mono_left hU
  have ht : Tendsto (fun t : ℝ × ℕ => η t.2 + t.1) (U : Filter (ℝ × ℕ)) (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using
      (hη.comp (displacement_index_tendsto.mono_left hU)).add
        (hrad.mono_right nhdsWithin_le_nhds)
  have hsub : interior F ⊆ (fun x => x + a) ⁻¹' K := by
    intro x hx
    obtain ⟨s,hs',hxs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    apply (signedSupport_nonpos_iff hn hK).mp
    have hleft := ((continuous_signedSupport hn hK).tendsto (x+a)).comp ((hlim x hx).const_add x)
    refine le_of_tendsto_of_tendsto hleft ht ?_
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs')]
        with r hr hr' using ⟨hr, hr'⟩
    have he : ∀ᶠ t in (U : Filter (ℝ × ℕ)), 0 < t.1 ∧ t.1 < s := hrad.eventually hsmall
    filter_upwards [he] with t htr
    obtain ⟨hd,hsup,hpos,hm⟩ := hk t.1 htr.1
    exact signedSupport_displacement_average_le hn hK (hi t.2) (hs t.2)
      ((closedBall_subset_ball htr.2).trans hxs) hd hsup hpos hm
  have hcl := closure_minimal hsub (hK.1.isClosed.preimage (continuous_id.add continuous_const))
  rw [hF.2.1.closure_interior_eq_closure_of_nonempty_interior hF.2.2,
    hF.1.isClosed.closure_eq] at hcl
  exact ⟨a, fun _ hx => hcl hx⟩

end Crossing.Contact
end
