import Frontier.DomainTrace

/-! The cutoff can be identically one on the full closure of V. Hence
the two singular masses are retained without taking increasing plateaux. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K U : Set (Model.X n)}

theorem local_trace_plateau (hc : IsCompact K) (ho : IsOpen U) (hi : K ⊆ U) :
    ∃ (W : Set (Model.X n)) (ζ : Model.X n → ℝ), IsOpen W ∧
      IsCompact (closure W) ∧ closure W ⊆ U ∧ K ⊆ W ∧
      Continuous ζ ∧ HasCompactSupport ζ ∧ (∀ x, ζ x ∈ Icc (0:ℝ) 1) ∧
      tsupport ζ ⊆ W ∧ ∀ x ∈ K, ζ x = 1 := by
  obtain ⟨W,hw,hkw,hwu,hcw⟩ := exists_open_between_and_isCompact_closure hc ho hi
  obtain ⟨A,ha,hka,haw,_⟩ := exists_open_between_and_isCompact_closure hc hw hkw
  obtain ⟨ζ,h1,h0,hcζ,hζ⟩ := exists_continuous_one_zero_of_isCompact hc ha.isClosed_compl
    (disjoint_compl_right.mono_left hka)
  refine ⟨W,ζ,hw,hcw,hwu,hkw,ζ.continuous,hcζ,hζ,?_,fun x hx => h1 hx⟩
  apply Subset.trans (closure_minimal _ isClosed_closure) haw
  intro x hx
  exact subset_closure (show x ∈ A by
    by_contra h
    exact hx (h0 (show x ∈ Aᶜ from h)))

end Crossing.Contact
end
