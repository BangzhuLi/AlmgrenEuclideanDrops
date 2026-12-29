module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K : Set X} {F : X → ℝ} {x : X}

/-- A convex minorant of zero admits a supporting vector at every interior
point. No boundary continuity or prior differentiability is required. -/
theorem supporting_plane (hc : ConvexOn ℝ K F) (hm : ∀ y ∈ K, F y ≤ 0)
    (hx : x ∈ interior K) : ∃ v : X, ∀ y ∈ K, F x + inner ℝ v (y-x) ≤ F y := by
  let E := {p : X × ℝ | p.1 ∈ K ∧ F p.1 ≤ p.2}
  have hE : Convex ℝ E := hc.convex_epigraph
  have hhigh : (x, (1 : ℝ)) ∈ interior E := by
    have hsub : interior K ×ˢ Ioi (0 : ℝ) ⊆ interior E := by
      apply (isOpen_interior.prod isOpen_Ioi).subset_interior_iff.mpr
      exact fun p hp => ⟨interior_subset hp.1, (hm _ (interior_subset hp.1)).trans hp.2.le⟩
    exact hsub ⟨hx, show (0 : ℝ) < 1 from zero_lt_one⟩
  have hlow : (x, F x) ∉ interior E := by
    intro h
    let j := fun t : ℝ => (x, t)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hsub : j ⁻¹' E ⊆ Ici (F x) := fun t ht => ht.2
    have hbad : F x ∈ interior (Ici (F x)) :=
      interior_mono hsub (preimage_interior_subset_interior_preimage (t := E) hj h)
    simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hbad
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hE.interior isOpen_interior hlow
  have hbound : E ⊆ {p | L p ≤ L (x, F x)} := by
    have hsub : interior E ⊆ {p | L p ≤ L (x, F x)} := fun p hp => (hL p hp).le
    have hcl := closure_minimal hsub (isClosed_le L.continuous continuous_const)
    rw [hE.closure_interior_eq_closure_of_nonempty_interior ⟨_, hhigh⟩] at hcl
    exact subset_closure.trans hcl
  let c := -L (0,1)
  let A : X →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hsplit (y : X) (t : ℝ) : L (y,t) = A y - t * c := by
    rw [show (y,t) = (y, (0 : ℝ)) + t • ((0,1) : X × ℝ) by ext <;> simp, map_add, map_smul]
    change L (y,0) + t * L (0,1) = L (y,0) - t * -L (0,1)
    rw [mul_neg, sub_neg_eq_add]
  have hcpos : 0 < c := by
    have h := hL _ hhigh
    rw [hsplit, hsplit] at h
    by_contra! hneg
    linarith only [h, hneg, mul_nonneg_of_nonpos_of_nonpos (hm _ (interior_subset hx)) hneg]
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  refine ⟨c⁻¹ • (InnerProductSpace.toDual ℝ X).symm A, fun y hy => ?_⟩
  have h : L (y,F y) ≤ L (x,F x) := hbound (show (y,F y) ∈ E from ⟨hy, le_rfl⟩)
  rw [hsplit, hsplit] at h
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_sub]
  have hh : c⁻¹ * (A y - A x) ≤ F y - F x := (inv_mul_le_iff₀ hcpos).mpr (by linarith only [h])
  linarith only [hh]

end Crossing.Contact

