module

public import Frontier.SupportFrontier

@[expose] public section

/-! A uniform step size for a strictly inward field on a compact convex set. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {W : X → X}

/-- For a unit direction at a point of K either the velocity pairs negatively
with it, or some point of K already lies strictly farther in that direction.
The latter witness still works in a neighborhood of time zero. -/
theorem inward_mapsTo (hk : IsCompact K) (hc : Convex ℝ K) (hw : Continuous W)
    (hin : ∀ y v, Outer K y v → inner ℝ v (W y) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (fun x => x + t • W x) K K := by
  let S := K ×ˢ Metric.sphere (0 : X) 1
  let Q := fun (t : ℝ) (p : X × X) =>
    inner ℝ p.2 (W p.1) < 0 ∨ ∃ y ∈ K, 0 < inner ℝ p.2 (y - (p.1 + t • W p.1))
  have hS : IsCompact S := hk.prod (isCompact_sphere _ _)
  have hQ : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ S, Q t p := by
    apply hS.eventually_forall_of_forall_eventually
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hv' : ‖v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
    by_cases h : ∀ y ∈ K, inner ℝ v (y-x) ≤ 0
    · have hneg := hin x v ⟨hx,hv',h⟩
      have ha : Continuous (fun z : ℝ × X × X => inner ℝ z.2.2 (W z.2.1)) :=
        continuous_snd.snd.inner (hw.comp continuous_snd.fst)
      exact (ha.continuousAt.eventually (gt_mem_nhds hneg)).mono fun _ hz => Or.inl hz
    · push Not at h
      obtain ⟨y,hy,hpos⟩ := h
      let a := fun z : ℝ × X × X => inner ℝ z.2.2 (y - (z.2.1 + z.1 • W z.2.1))
      have ha : Continuous a :=
        continuous_snd.snd.inner (continuous_const.sub
          (continuous_snd.fst.add (continuous_fst.smul (hw.comp continuous_snd.fst))))
      have hp : 0 < a (0,x,v) := by simpa only [a,zero_smul,add_zero] using hpos
      exact (ha.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hz =>
        Or.inr ⟨y,hy,hz⟩
  filter_upwards [hQ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hq ht
  intro x hx
  change 0 < t at ht
  by_contra hout
  obtain ⟨L,r,hL,hr⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hout
  let u := (InnerProductSpace.toDual ℝ X).symm L
  have hu (z : X) : inner ℝ u z = L z := by
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
  have hsep (y : X) (hy : y ∈ K) : inner ℝ u (y - (x + t • W x)) < 0 := by
    rw [hu,map_sub]
    exact sub_neg.mpr ((hL y hy).trans hr)
  have hne : u ≠ 0 := by
    intro he
    have ho := hsep x hx
    rw [he,inner_zero_left] at ho
    exact lt_irrefl _ ho
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hs (y : X) (hy : y ∈ K) : inner ℝ v (y - (x + t • W x)) < 0 := by
    unfold v
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (by positivity) (hsep y hy)
  have hvS : (x,v) ∈ S := ⟨hx,Metric.mem_sphere.mpr (by rwa [dist_zero_right])⟩
  rcases hq (x,v) hvS with hn | ⟨y,hy,hy'⟩
  · have hh := hs x hx
    rw [sub_add_eq_sub_sub,sub_self,zero_sub,inner_neg_right,real_inner_smul_right] at hh
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg ht hn)).not_ge hh.le
  · exact hy'.not_ge (hs y hy).le

end Crossing.Contact
end
