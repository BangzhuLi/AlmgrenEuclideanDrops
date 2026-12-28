import Frontier.ShiftConfinement
import Frontier.PlanDisplacement

/-! Compactness of minimizing shifts by a single plan refinement.
No convergence of the source sets or bound on the first moment is needed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {S : ℕ → Set (Model.X n)} {E : Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}

theorem constant_target_mass {ν : FiniteMeasure (Model.X n × Model.X n)}
    {K : Set (Model.X n)} (h : Model.coupling K E ν) :
    ν.toMeasure univ = volume E := by
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using
    congrArg (fun μ : Measure (Model.X n) => μ univ) h.2.2

theorem bounded_shift_subsequence {u : ℕ → Model.X n} (he : volume E ≠ 0)
    (ht : IsTightMeasureSet (range fun j => (π j).toMeasure))
    (hp : ∀ j, Model.coupling (S j) E (π j))
    (hm : ∀ j t, planCost (π j).toMeasure (u j) ≤ planCost (π j).toMeasure t) :
    ∃ (t : Model.X n) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 t) := by
  obtain ⟨l,ν,hne,hl,hν⟩ := varying_plans_refinement ht hp
  have hne' : ν.toMeasure ≠ 0 := by
    have hmass : Tendsto (fun j => (π j).toMeasure.real univ) l
        (𝓝 (ν.toMeasure.real univ)) := by
      let b := BoundedContinuousFunction.const (Model.X n × Model.X n) (1:ℝ)
      have h := ((FiniteMeasure.continuous_integral_boundedContinuousFunction b).tendsto ν).comp hν
      simpa only [Function.comp_def,b,BoundedContinuousFunction.const_apply,
        integral_const,smul_eq_mul,mul_one] using h
    have heq : (volume E).toReal = ν.toMeasure.real univ := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hmass
      exact Eventually.of_forall fun j => congrArg ENNReal.toReal (constant_target_mass (hp j)).symm
    have hv := (constant_target_mass (hp 0)).symm.trans_ne (measure_ne_top _ _)
    intro hz
    rw [hz] at heq
    exact (ENNReal.toReal_pos he hv).ne (by simpa using heq.symm)
  obtain ⟨R,hR⟩ := shiftGain_confinement
    (continuous_snd.sub continuous_fst) ht hν hne'
  have hf : ∃ᶠ j in atTop, u j ∈ closedBall 0 R := by
    have hu : ∀ᶠ j in l, u j ∈ closedBall 0 R := hR.mono fun j hj =>
      mem_closedBall_zero_iff.mpr (hj _ (hm j))
    exact hu.frequently.filter_mono hl
  obtain ⟨t,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : Model.X n) R).tendsto_subseq' hf
  exact ⟨t,φ,hφ,hlim⟩

end Crossing.Contact.Alignment
end
