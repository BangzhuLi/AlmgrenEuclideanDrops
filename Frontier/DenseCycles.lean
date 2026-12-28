import Frontier.Cycles

/-! Rockafellar potential without a bounded target. Density of the first
projection and finite dimension guarantee finiteness on the whole space. -/
open Set MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
noncomputable section
namespace Crossing.Cycles
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Γ : Set (X × X)}

private theorem dense_gain_affine (a : Γ) (l : List Γ) (x y : X) (s t : ℝ) (h : s + t = 1) :
    gain a l (s • x + t • y) = s * gain a l x + t * gain a l y := by
  induction l generalizing a with
  | nil =>
    simp only [gain, inner_sub_right, inner_add_right, real_inner_smul_right]
    linarith only [congrArg (fun r : ℝ => r * inner ℝ a.val.2 a.val.1) h]
  | cons b l ih =>
    simp only [gain, ih]
    linarith only [congrArg (fun r : ℝ => r * inner ℝ a.val.2 (b.val.1 - a.val.1)) h]

private theorem dense_gain_extend (a b : Γ) (l : List Γ) (x : X) :
    gain a (l ++ [b]) x = gain a l b.val.1 + inner ℝ b.val.2 (x - b.val.1) := by
  induction l generalizing a with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, gain, ih, add_assoc]


variable [FiniteDimensional ℝ X]

theorem dense_cyclic_bddAbove (hd : Dense (Prod.fst '' Γ)) (hcy : Cyclic Γ)
    (a : Γ) (x : X) : BddAbove (range fun l : List Γ => gain a l x) := by
  let D := {v | BddAbove (range fun l : List Γ => gain a l v)}
  have hD : Dense D := by
    refine hd.mono ?_
    rintro _ ⟨z,hz,rfl⟩
    let b : Γ := ⟨z,hz⟩
    refine ⟨-inner ℝ z.2 (a.val.1-z.1),?_⟩
    rintro _ ⟨l,rfl⟩
    have h := hcy a (l ++ [b])
    rw [dense_gain_extend] at h
    change gain a l z.1 ≤ -inner ℝ z.2 (a.val.1-z.1)
    change gain a l z.1 + inner ℝ z.2 (a.val.1-z.1) ≤ 0 at h
    linarith
  have hconv : Convex ℝ D := by
    rintro u ⟨U,hU⟩ v ⟨V,hV⟩ s t hs ht h
    refine ⟨s * U + t * V,?_⟩
    rintro _ ⟨l,rfl⟩
    change gain a l (s • u + t • v) ≤ s * U + t * V
    rw [dense_gain_affine a l u v s t h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hU (mem_range_self l)) hs)
      (mul_le_mul_of_nonneg_left (hV (mem_range_self l)) ht)
  have hspan : affineSpan ℝ D = ⊤ := by
    have hclosed : IsClosed (affineSpan ℝ D : Set X) :=
      AffineSubspace.closed_of_finiteDimensional _
    have hs := closure_minimal (subset_affineSpan ℝ D) hclosed
    exact top_unique fun w _ => hs (hD w)
  have hi := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  have he := hconv.interior_closure_eq_interior_of_nonempty_interior hi
  rw [hD.closure_eq,interior_univ] at he
  change x ∈ D
  exact interior_subset (he ▸ (mem_univ x) : x ∈ interior D)

theorem potential_of_dense (hd : Dense (Prod.fst '' Γ)) (hcy : Cyclic Γ) :
    ∃ f : X → ℝ, ConvexOn ℝ univ f ∧ ∀ w ∈ Γ, IsSubgradientOn f univ w.1 w.2 := by
  obtain ⟨_,⟨w,hw,rfl⟩⟩ := hd.nonempty
  let a : Γ := ⟨w, hw⟩
  have hbd := dense_cyclic_bddAbove hd hcy a
  let f (x : X) := ⨆ l : List Γ, gain a l x
  have hle (l : List Γ) (x : X) : gain a l x ≤ f x := le_ciSup (hbd x) l
  refine ⟨f, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ s t hs ht h
    refine ciSup_le fun l => ?_
    rw [dense_gain_affine a l x y s t h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle l x) hs)
      (mul_le_mul_of_nonneg_left (hle l y) ht)
  · intro z hz x _
    let b : Γ := ⟨z, hz⟩
    apply le_sub_iff_add_le.mp
    refine ciSup_le fun l => le_sub_iff_add_le.mpr ?_
    exact (dense_gain_extend a b l x).symm.le.trans (hle (l ++ [b]) x)


end Crossing.Cycles
end
