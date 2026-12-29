module

public import Frontier.LocalGraph

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} {N : X → X} {x y : X} {ρ r B M : ℝ}

omit [FiniteDimensional ℝ X] in
theorem tangent_graph_mono (h : TangentGraph K N y ρ B) (hr : r ≤ ρ) (hb : B ≤ M) :
    TangentGraph K N y r M := by
  obtain ⟨G,hg,he,hd⟩ := h
  refine ⟨G,hg,fun z hz hv hzy => he z hz hv (hzy.trans hr),fun e hv he => ?_⟩
  obtain ⟨W,A,J,L,hw,hh⟩ := hd e hv he
  refine ⟨W,A,J,L,hw,fun t ht => ?_⟩
  obtain ⟨ho,hw,ha,hj,hl,bw,bj,bl⟩ := hh t (ht.trans_le (by linarith only [hr]))
  exact ⟨ho,hw,ha,hj,hl,bw.trans hb,bj.trans hb,bl.trans hb⟩

omit [FiniteDimensional ℝ X] in
/-- Uniformize both constants without asking that the graph itself be
globally defined by one common chart. -/
theorem compact_tangent_graphs (hk : IsCompact (skin K))
    (hl : ∀ x ∈ skin K, ∃ ρ B : ℝ, 0 < ρ ∧
      ∀ᶠ y in 𝓝[skin K] x, TangentGraph K N y ρ B) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ∀ y ∈ skin K, TangentGraph K N y ρ B := by
  let p := fun s : Set X => ∃ ρ B : ℝ, 0 < ρ ∧ ∀ y ∈ s, TangentGraph K N y ρ B
  apply hk.induction_on (p := p)
  · exact ⟨1,0,one_pos,fun _ h => (notMem_empty _ h).elim⟩
  · rintro s t hst ⟨ρ,B,hρ,he⟩
    exact ⟨ρ,B,hρ,fun y hy => he y (hst hy)⟩
  · rintro s t ⟨r,B,hr,hb⟩ ⟨R,M,hR,hm⟩
    refine ⟨min r R,max B M,lt_min hr hR,fun y hy => ?_⟩
    rcases hy with h|h
    · exact tangent_graph_mono (hb y h) (min_le_left _ _) (le_max_left _ _)
    · exact tangent_graph_mono (hm y h) (min_le_right _ _) (le_max_right _ _)
  · intro x hx
    obtain ⟨ρ,B,hρ,he⟩ := hl x hx
    exact ⟨_,he,ρ,B,hρ,fun _ hy => hy⟩

end Crossing.Contact
end
