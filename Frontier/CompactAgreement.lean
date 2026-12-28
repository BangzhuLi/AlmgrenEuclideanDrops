import Frontier.DomainTrace

/-! One sequence of Lipschitz convex functions works on all compact
subsets of the open domain. Their Lipschitz constants may diverge. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ : Model.X n → ℝ} {Ω : Set (Model.X n)}

theorem compact_convex_agreement (ho : IsOpen Ω) (hc : ConvexOn ℝ Ω ψ) :
    ∃ (L : ℕ → ℝ≥0) (Φ : ℕ → Model.X n → ℝ), (∀ i, LipschitzWith (L i) (Φ i)) ∧
      (∀ i, ConvexOn ℝ univ (Φ i)) ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, EqOn ψ (Φ i) K := by
  obtain ⟨V,hV,h⟩ := open_chart_cover ho
  let K (j : ℕ) := ⋃ i ∈ Finset.range j, closure (V i)
  have ext (j : ℕ) : ∃ (L : ℝ≥0) (φ : Model.X n → ℝ),
      LipschitzWith L φ ∧ ConvexOn ℝ univ φ ∧ EqOn ψ φ (K j) := by
    have hK : IsCompact (K j) :=
      (Finset.range j).isCompact_biUnion fun i _ => (h i).2.1
    have hsub : K j ⊆ Ω :=
      iUnion_subset fun i => iUnion_subset fun _ => (h i).2.2
    obtain ⟨hk,hi⟩ := compact_hull_inside hK hc.1 ho hsub
    have hs : K j ⊆ closure (convexHull ℝ (K j)) :=
      (subset_convexHull ℝ _).trans subset_closure
    obtain ⟨L,hL⟩ := (hc.locallyLipschitzOn_interior.mono
      (show closure (convexHull ℝ (K j)) ⊆ interior Ω by rwa [ho.interior_eq])
      ).exists_lipschitzOnWith_of_compact hk
    rcases (K j).eq_empty_or_nonempty with he|he
    · rw [he]
      exact ⟨0,fun _ => 0,LipschitzWith.const _,convexOn_const _ convex_univ,eqOn_empty _ _⟩
    obtain ⟨φ,hφ,hd,heq⟩ := convex_lipschitz_extension
      (hc.subset hi (convex_convexHull ℝ _).closure) hL (he.mono hs)
    exact ⟨L,φ,hφ,hd,heq.mono hs⟩
  choose L Φ hl hv he using ext
  refine ⟨L,Φ,hl,hv,?_⟩
  intro D hd hi
  obtain ⟨s,hs⟩ := hd.elim_finite_subcover V (fun i => (h i).1) (by rwa [hV])
  filter_upwards [eventually_gt_atTop (s.sup id)] with j hj
  apply (he j).mono
  refine hs.trans (iUnion_subset fun i => iUnion_subset fun hsi => ?_)
  have hij : i < j := lt_of_le_of_lt (Finset.le_sup (f := id) hsi) hj
  exact subset_closure.trans (subset_iUnion_of_subset i
    (subset_iUnion_of_subset (Finset.mem_range.mpr hij) Subset.rfl))

end Crossing.Contact
end
