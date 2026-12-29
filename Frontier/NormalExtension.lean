module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! Smooth extension from local ambient representatives. Only their values
on the prescribed closed set have to agree. -/
open Set Filter
open scoped Topology ContDiff Manifold

namespace Crossing.Contact

/-- Prescribe a singleton on the set, and leave all values admissible off
the set. A smooth partition of unity glues the local selections. -/
theorem smooth_extension_of_local {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {N : X → Y} {k : ℕ} (hs : IsClosed s)
    (hl : ∀ x ∈ s, ∃ F : X → Y, ContDiffAt ℝ k F x ∧
      ∀ᶠ y in 𝓝[s] x, F y = N y) :
    ∃ V : X → Y, ContDiff ℝ k V ∧ EqOn V N s := by
  let t : X → Set Y := fun x => {z | x ∈ s → z = N x}
  have ht (x : X) : Convex ℝ (t x) := (convex_singleton _).setOfPred_const_imp
  have hloc (x : X) : ∃ U ∈ 𝓝 x, ∃ F : X → Y, ContDiffOn ℝ k F U ∧
      ∀ y ∈ U, F y ∈ t y := by
    by_cases hx : x ∈ s
    · obtain ⟨F,hF,heq⟩ := hl x hx
      have h₁ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k F y := hF.eventually (by simp)
      have h₂ : ∀ᶠ y in 𝓝 x, y ∈ s → F y = N y := eventually_nhdsWithin_iff.mp heq
      exact ⟨_, h₁.and h₂, F, fun _ hy => hy.1.contDiffWithinAt, fun _ hy => hy.2⟩
    · exact ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, fun _ => 0, contDiffOn_const,
        fun _ hy h => (hy h).elim⟩
  obtain ⟨V,hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, X) (n := k) ht
    (fun x => by
      obtain ⟨U,hU,F,hF,hm⟩ := hloc x
      exact ⟨U,hU,F,hF.contMDiffOn,hm⟩)
  exact ⟨V,V.contMDiff.contDiff,fun x hx => hV x hx⟩

/-- A normal field on a compact set admits a global C² extension as soon
as it has local C² representatives relative to that set. -/
theorem normal_extension {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {s : Set X} {N : X → X} (hs : IsCompact s)
    (hl : ∀ x ∈ s, ∃ F : X → X, ContDiffAt ℝ 2 F x ∧
      ∀ᶠ y in 𝓝[s] x, F y = N y) :
    ∃ V : X → X, ContDiff ℝ 2 V ∧ EqOn V N s :=
  smooth_extension_of_local (k := 2) hs.isClosed hl

end Crossing.Contact
