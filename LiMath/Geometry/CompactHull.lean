module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-! Compactness of the ordinary convex hull, using bounded-size simplex images. -/
open Set

namespace LiMath.Geometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A compact subset of a finite-dimensional real normed space has compact
convex hull. This also covers the empty set and dimension zero. -/
theorem compact_hull {K : Set X} (hk : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let bary (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → K)) : X :=
    ∑ i, p.1.weights i • (p.2 i).val
  have he : convexHull ℝ K =
      ⋃ m : Fin (Module.finrank ℝ X + 2), Set.range (bary m.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hz, hind, hw, hsum, hpoint⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hsize : Fintype.card ι ≤ Module.finrank ℝ X + 1 :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      have hp : w ∘ e ∈ Set.range
          (fun p : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)) => (p.weights : _ → ℝ)) := by
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        exact ⟨Set.mem_iInter.mpr fun i => (hw (e i)).le, (e.sum_comp w).trans hsum⟩
      obtain ⟨p, heq⟩ := hp
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hsize⟩,
        ⟨p, fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩⟩, ?_⟩
      change ∑ i, p.weights i • z (e i) = x
      simp only [show ∀ i, p.weights i = w (e i) from fun i => congrFun heq i]
      exact (e.sum_comp (fun i => w i • z i)).trans hpoint
    · intro hx
      obtain ⟨m, p, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ K).sum_mem
        (fun i _ => p.1.nonneg i) p.1.total_of_fintype
        (fun i _ => subset_convexHull ℝ K (p.2 i).property)
  rw [he]
  refine isCompact_iUnion fun m => ?_
  apply isCompact_range
  unfold bary
  apply continuous_finsetSum
  intro i _
  exact ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

/-- Compactness of the convex hull of the graph over a compact domain. -/
theorem compact_graph_hull {K : Set X} {f : X → ℝ} (hk : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (convexHull ℝ ((fun x => (x, f x)) '' K)) :=
  compact_hull (hk.image_of_continuousOn (continuousOn_id.prodMk hf))

end LiMath.Geometry

