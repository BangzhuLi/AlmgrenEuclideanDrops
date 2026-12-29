module

public import Frontier.FillRadius
public import Frontier.BallFill

@[expose] public section

/-! Preserving the mass by filling a small ball. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- A measurable patch in the complement, allowing a zero deficit.
Only the volume of the unused part of the ambient ball matters. -/
theorem exists_volume_patch (hn : 1 ≤ n) (he : MeasurableSet E)
    (ha : Model.finitePerimeter A)
    (hEa : E ∩ closedBall q ρ ⊆ A) (hρ : 0 < ρ)
    (hle : volume C ≤ volume (Eᶜ ∩ closedBall q ρ)) (hε : 0 ≤ ε)
    (hb : ∀ t : ℝ, 0 < t → t ≤ ρ →
      Model.finitePerimeter (A ∪ closedBall q t) ∧
      (Model.perimeter (A ∪ closedBall q t)).toReal ≤ (Model.perimeter A).toReal + ε) :
    ∃ D : Set (Model.X n), MeasurableSet D ∧ D ⊆ closedBall q ρ ∧ Disjoint E D ∧
      volume C = volume D ∧ Model.finitePerimeter (A ∪ D) ∧
        (Model.perimeter (A ∪ D)).toReal ≤ (Model.perimeter A).toReal + ε := by
  rcases eq_or_ne (volume C) 0 with h|h
  · refine ⟨∅,MeasurableSet.empty,empty_subset _,disjoint_empty _,?_,?_⟩
    · rwa [measure_empty]
    rw [union_empty]
    exact ⟨ha,le_add_of_nonneg_right hε⟩
  obtain ⟨t,ht,htρ,hm⟩ := exists_fill_radius hn he hρ (pos_of_ne_zero h) hle
  have hsub := closedBall_subset_closedBall (x := q) htρ
  have hEq : A ∪ (Eᶜ ∩ closedBall q t) = A ∪ closedBall q t := by
    refine Subset.antisymm (union_subset_union Subset.rfl inter_subset_right) ?_
    rintro x (hx|hx)
    · exact Or.inl hx
    by_cases hxe : x ∈ E
    · exact Or.inl (hEa ⟨hxe,hsub hx⟩)
    · exact Or.inr ⟨hxe,hx⟩
  refine ⟨_,he.compl.inter measurableSet_closedBall,inter_subset_right.trans hsub,
    disjoint_left.mpr (fun _ hx hy => hy.1 hx),hm,?_⟩
  rw [hEq]
  exact hb t ht htρ

end Crossing.Contact
end
