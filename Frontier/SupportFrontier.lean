module

public import Frontier.BoundaryAtlas

@[expose] public section

/-! Supporting boundary versus topological frontier. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {x n : X} {c : ℝ}

theorem outer_on_frontier (h : Outer K x n) : x ∈ frontier K := by
  refine ⟨subset_closure h.1,fun hi => ?_⟩
  let p := fun t : ℝ => x + t • n
  have hp : p 0 = x := by simp [p]
  have hd : HasDerivAt p n 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const n).const_add x)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ K :=
    hd.continuousAt (mem_interior_iff_mem_nhds.mp (by rwa [hp]))
  have hz := outer_tangent (show Outer K (p 0) n by rwa [hp]) hh hd
  rw [real_inner_self_eq_norm_sq,h.2.1] at hz
  norm_num at hz

variable [FiniteDimensional ℝ X]

theorem frontier_outer (hcl : IsClosed K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hx : x ∈ frontier K) : ∃ n, Outer K x n := by
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hx.2
  have hbd : K ⊆ {p | L p ≤ L x} := by
    have hs : interior K ⊆ {p | L p ≤ L x} := fun p hp => (hL p hp).le
    have h := closure_minimal hs (isClosed_le L.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at h
    exact subset_closure.trans h
  let v := (InnerProductSpace.toDual ℝ X).symm L
  have hv (z : X) : inner ℝ v z = L z := by unfold v; rw [InnerProductSpace.toDual_symm_apply]
  have hn : v ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := hi
    have ht := hL y hy
    rw [← hv,← hv,h,inner_zero_left,inner_zero_left] at ht
    exact lt_irrefl _ ht
  refine ⟨‖v‖⁻¹ • v,hcl.frontier_subset hx,?_,fun z hz => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [real_inner_smul_left,hv,map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hbd hz))

theorem skin_eq_frontier (hcl : IsClosed K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) : skin K = frontier K := by
  ext z
  exact ⟨fun ⟨_,hn⟩ => outer_on_frontier hn,frontier_outer hcl hc hi⟩

theorem strict_of_support_gap (hcl : IsClosed K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hc₀ : 0 < c)
    (hu : ∀ y n, Outer K y n → ∀ p ∈ K, c * ‖p-y‖^2 ≤ inner ℝ n (y-p)) :
    StrictConvex ℝ K := by
  intro x hx y hy hxy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ K := hc hx hy ha.le hb.le hab
  by_contra hh
  obtain ⟨n,hn⟩ := frontier_outer hcl hc hi (show z ∈ frontier K from ⟨subset_closure hz,hh⟩)
  have hd : x ≠ z := by
    intro he
    have ht : b • (y-x) = 0 := by
      calc
        _ = z - (a+b) • x := by dsimp [z]; module
        _ = 0 := by rw [hab,one_smul,he,sub_self]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hb.ne')).symm
  have ht := transverse_of_support hc₀ (hu _ _ hn _ hx) hd
  have hn' := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha ht)
    (mul_nonpos_of_nonneg_of_nonpos hb.le (hn.2.2 y hy))
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
    show a • (x-z)+b • (y-z) = 0 by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]; exact sub_self _,
    inner_zero_right] at hn'
  exact lt_irrefl _ hn'

end Crossing.Contact
end
