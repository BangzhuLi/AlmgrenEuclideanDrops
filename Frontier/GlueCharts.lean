import Frontier.SingularUnique

/-! A countable collection of relatively compact open sets suffices even
when the ambient trace of the Hessian need not be globally finite. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem open_chart_cover (ho : IsOpen S) :
    ∃ V : ℕ → Set (Model.X n), (⋃ i, V i) = S ∧
      ∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ S := by
  let : LocallyCompactSpace S := ho.locallyCompactSpace
  let K (i : ℕ) : Set (Model.X n) := Subtype.val '' compactCovering S i
  have hK (i : ℕ) : IsCompact (K i) :=
    (isCompact_compactCovering S i).image continuous_subtype_val
  have hsub (i : ℕ) : K i ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  choose V hv hi hs hc using fun i =>
    exists_open_between_and_isCompact_closure (hK i) ho (hsub i)
  refine ⟨V,?_,fun i => ⟨hv i,hc i,hs i⟩⟩
  apply Subset.antisymm (iUnion_subset fun i => subset_closure.trans (hs i))
  intro x hx
  let y : S := ⟨x,hx⟩
  obtain ⟨i,hy⟩ := exists_mem_compactCovering y
  exact mem_iUnion.mpr ⟨i,hi i ⟨y,hy,rfl⟩⟩

theorem glue_open_tests {W : ℕ → Set (Model.X n)} (ho : ∀ i, IsOpen (W i))
    (ρ : ℕ → Measure (Model.X n)) (hv : IsOpen V) (hs : V ⊆ ⋃ i, W i)
    (he : ∀ i, (ρ i).restrict (W i ∩ V) = μ.restrict (W i ∩ V)) :
    (Measure.sum (fun i => (ρ i).restrict (disjointed W i))).restrict V =
      μ.restrict V := by
  have hm := MeasurableSet.disjointed (fun i => (ho i).measurableSet)
  have h := congrArg (fun m : Measure (Model.X n) => m.restrict V)
    (Measure.restrict_iUnion (μ := μ) (disjoint_disjointed W) hm)
  change (μ.restrict (⋃ i, disjointed W i)).restrict V =
    (Measure.sum (fun i => μ.restrict (disjointed W i))).restrict V at h
  rw [iUnion_disjointed,Measure.restrict_restrict_of_subset hs] at h
  refine Eq.trans ?_ h.symm
  rw [Measure.restrict_sum _ hv.measurableSet,Measure.restrict_sum _ hv.measurableSet]
  apply congrArg Measure.sum
  funext i
  have hsub : V ∩ disjointed W i ⊆ W i ∩ V :=
    fun _ hx => ⟨disjointed_le W i hx.2,hx.1⟩
  rw [Measure.restrict_restrict hv.measurableSet,Measure.restrict_restrict hv.measurableSet,
    ← Measure.restrict_restrict_of_subset (μ := ρ i) hsub,
    ← Measure.restrict_restrict_of_subset (μ := μ) hsub,he]

end Crossing.Contact
end
