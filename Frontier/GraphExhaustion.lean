module

public import Frontier.Optimality

@[expose] public section

/-! A full graph can be recovered from a countable exhaustion of a
plan by graphs. The local maps need only agree on the plan almost surely. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
noncomputable section
namespace Crossing.OT
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [Nonempty Y]

theorem measurable_stationary_limit {f : ℕ → X → Y} (hf : ∀ j, Measurable (f j)) :
    ∃ F : X → Y, Measurable F ∧ ∀ x y, (∀ᶠ j in atTop, f j x = y) → F x = y := by
  classical
  let D := ⋃ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m), {x | f m x = f n x}
  have hD : MeasurableSet D :=
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hf m) (hf n)
  let y₀ := Classical.arbitrary Y
  let g (n : ℕ) := D.piecewise (f n) (fun _ => y₀)
  have hlim (x : X) : ∃ y, ∀ᶠ n in atTop, g n x = y := by
    by_cases hx : x ∈ D
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      refine ⟨f i x,?_⟩
      filter_upwards [eventually_ge_atTop i] with j hj
      rw [show g j x = f j x by simp [g,hx]]
      exact mem_iInter.mp (mem_iInter.mp hi j) hj
    · exact ⟨y₀,Eventually.of_forall fun j => by simp [g,hx]⟩
  choose F hF using hlim
  refine ⟨F,measurable_of_tendsto_metrizable
    (f := g) (fun n => (hf n).piecewise hD measurable_const) ?_,?_⟩
  · exact tendsto_pi_nhds.mpr fun x =>
      tendsto_const_nhds.congr' ((hF x).mono fun _ hn => hn.symm)
  · intro x y h
    obtain ⟨i,hi⟩ := eventually_atTop.1 h
    have hx : x ∈ D :=
      mem_iUnion.mpr ⟨i,mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
        (hi j hj).trans (hi i le_rfl).symm⟩
    obtain ⟨j,hj,hy⟩ := ((hF x).and h).exists
    exact hj.symm.trans ((show g j x = f j x by simp [g,hx]).trans hy)

theorem graph_of_restricted_graphs {π : Measure Z} {p : Z → X} {q : Z → Y}
    {U : ℕ → Set Z} (hu : ∀ n, MeasurableSet (U n))
    (hex : ∀ z, ∀ᶠ n in atTop, z ∈ U n)
    (h : ∀ n, ∃ f : X → Y, Measurable f ∧ ∀ᵐ z ∂π.restrict (U n), f (p z) = q z) :
    ∃ F : X → Y, Measurable F ∧ ∀ᵐ z ∂π, F (p z) = q z := by
  choose f hf hf' using h
  obtain ⟨F,hF,hlim⟩ := measurable_stationary_limit hf
  have hall : ∀ᵐ z ∂π, ∀ n, z ∈ U n → f n (p z) = q z :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' (hu n)).mp (hf' n)
  refine ⟨F,hF,?_⟩
  filter_upwards [hall] with z hz
  exact hlim _ _ ((hex z).mono fun n hn => hz n hn)

end Crossing.OT
end
