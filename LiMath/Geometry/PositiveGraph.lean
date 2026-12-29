module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! A finite positive representation for points of a graph hull.
The two projected identities share the same weights and points. -/

namespace LiMath.Geometry

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {K : Set X}
  {g : X → ℝ} {x : X} {t : ℝ}

/-- A point of the convex hull of a graph is a strictly positive finite
combination of graph points. This needs no regularity of the function. -/
theorem positive_graph_combination (h : (x, t) ∈ convexHull ℝ ((fun y => (y, g y)) '' K)) :
    ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (p : Fin (k+1) → X),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ K) ∧
      (∑ i, w i • p i) = x ∧ (∑ i, w i * g (p i)) = t := by
  obtain ⟨ι, _, z, w, hgraph, _, hw, hm, hpair⟩ := eq_pos_convex_span_of_mem_convexHull h
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm.trans_ne one_ne_zero)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (k+1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  have hz (j : ι) : (z j).1 ∈ K ∧ g (z j).1 = (z j).2 := by
    obtain ⟨y, hy, he⟩ := hgraph (Set.mem_range_self j)
    rw [← he]
    exact ⟨hy, rfl⟩
  refine ⟨k, fun j => w (e j), fun j => (z (e j)).1, fun j => hw (e j),
    (e.sum_comp w).trans hm, fun j => (hz (e j)).1, ?_, ?_⟩
  · rw [e.sum_comp (fun j => w j • (z j).1)]
    have hx := congrArg Prod.fst hpair
    rw [Prod.fst_sum] at hx
    exact hx
  · rw [e.sum_comp (fun j => w j * g (z j).1)]
    simp only [fun j => (hz j).2]
    have ht := congrArg Prod.snd hpair
    rw [Prod.snd_sum] at ht
    exact ht

end LiMath.Geometry
