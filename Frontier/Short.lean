module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-! A positive witness in the original space, with at most dimension plus one points. -/

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {s : Set X} {x : X}

/-- Carathéodory reindexed on a nonempty finite set, retaining strict positivity,
affine independence, and the cardinality bound in the ambient space. -/
theorem short_combination (hx : x ∈ convexHull ℝ s) :
    ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (p : Fin (k+1) → X),
      k ≤ Module.finrank ℝ X ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, p i ∈ s) ∧ (∑ i, w i • p i) = x ∧ AffineIndependent ℝ p := by
  obtain ⟨ι, inst, z, u, hz, hind, hu, hsum, hpoint⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hsize : Fintype.card ι ≤ Module.finrank ℝ X + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (k+1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  rw [hk] at hsize
  exact ⟨k, u ∘ e, z ∘ e, Nat.le_of_succ_le_succ hsize, fun i => hu (e i),
    (e.sum_comp u).trans hsum, fun i => hz (Set.mem_range_self _),
    (e.sum_comp (fun i => u i • z i)).trans hpoint, hind.comp_embedding e.toEmbedding⟩

end Crossing.Contact

