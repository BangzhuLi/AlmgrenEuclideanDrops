module

public import Frontier.Model
public import Mathlib.Topology.UniformSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

namespace Crossing.Contact

/-- Two-sided point approximation preserves convexity at a closed limit. -/
theorem convex_of_two_sided_approximation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → Set X} {K : Set X}
    (hK : IsClosed K) (hc : ∀ j, Convex ℝ (F j))
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∀ x ∈ K, ∃ y ∈ F j, dist x y < ε) ∧
      (∀ y ∈ F j, ∃ x ∈ K, dist x y < ε)) :
    Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε' := half_pos hε
  have hcont : Continuous (fun p : X × X => a • p.1 + b • p.2) :=
    (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (x,y))) _ hε'
  obtain ⟨j,hj,hj'⟩ := ((hlim δ hδ).and (hlim (ε/2) hε')).exists
  obtain ⟨u,hu,hxu⟩ := hj.1 x hx
  obtain ⟨v,hv,hyv⟩ := hj.1 y hy
  have huv : dist (u,v) (x,y) < δ := by
    rw [dist_comm,Prod.dist_eq]
    exact max_lt hxu hyv
  obtain ⟨z,hz,hz'⟩ := hj'.2 _ (hc j hu hv ha hb hab)
  refine ⟨z,hz,?_⟩
  rw [dist_comm]
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hz' (hδ' huv)).trans_eq (add_halves ε))

/-- Blaschke selection inside an arbitrary fixed compact set.
The limiting set here may be lower-dimensional. -/
theorem convex_selection {n : ℕ} {S : Set (Model.X n)} {E : ℕ → Set (Model.X n)}
    (hS : IsCompact S) (he : ∀ j, (E j).Nonempty) (hk : ∀ j, IsCompact (E j))
    (hc : ∀ j, Convex ℝ (E j)) (hs : ∀ j, E j ⊆ S) :
    ∃ (φ : ℕ → ℕ) (K : Set (Model.X n)), StrictMono φ ∧ K.Nonempty ∧ IsCompact K ∧
      Convex ℝ K ∧ K ⊆ S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∀ x ∈ K, ∃ y ∈ E (φ j), dist x y < ε) ∧
        (∀ y ∈ E (φ j), ∃ x ∈ K, dist x y < ε) := by
  let F : ℕ → NonemptyCompacts (Model.X n) := fun j => ⟨⟨E j,hk j⟩,he j⟩
  obtain ⟨K,hK,φ,hφ,hl⟩ :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact hS).tendsto_subseq
      (x := F) (fun j => hs j)
  have happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∀ x ∈ (K : Set (Model.X n)), ∃ y ∈ E (φ j), dist x y < ε) ∧
        (∀ y ∈ E (φ j), ∃ x ∈ (K : Set (Model.X n)), dist x y < ε) :=
    Metric.uniformity_basis_dist.uniformity_nonemptyCompacts.tendsto_right_iff.mp
      (Uniform.tendsto_nhds_right.mp hl)
  exact ⟨φ,K,hφ,K.nonempty,K.isCompact,
    convex_of_two_sided_approximation (F := E ∘ φ) K.isCompact.isClosed
      (fun j => hc (φ j)) happ,hK,happ⟩

end Crossing.Contact
