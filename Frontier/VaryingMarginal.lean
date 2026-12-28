import Frontier.VaryingPlans
import Frontier.RestrictedTest

/-! Paper I §6.1. Finite weak cluster plans have the right marginals.
Only convergence in symmetric difference is needed on the source side. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {S : ℕ → Set (Model.X n)} {K D E : Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}
  {ν : FiniteMeasure (Model.X n × Model.X n)} {l : Filter ℕ}

/-- Every refining weak limit is a coupling. This assertion uses no
common support bound. Finiteness follows from the fixed marginal. -/
theorem varying_plans_limit [l.NeBot] (hk : MeasurableSet K)
    (hs : ∀ j, MeasurableSet (S j))
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hπ : ∀ j, Model.coupling (S j) E (π j)) (hl : l ≤ atTop)
    (ht : Tendsto π l (𝓝 ν)) : Model.coupling K E ν := by
  have hfs (j : ℕ) : (π j).toMeasure univ = volume (S j) := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun μ : Measure (Model.X n) => μ univ) (hπ j).2.1
  have hfe (j : ℕ) : (π j).toMeasure univ = volume E := by
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using
      congrArg (fun μ : Measure (Model.X n) => μ univ) (hπ j).2.2
  have hv : volume K = volume E :=
    tendsto_nhds_unique (volume_tendsto_of_symmDiff hd)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hfe j).symm.trans (hfs j)))
  have hK : volume K < ⊤ := hv.trans_lt ((hfe 0).symm.trans_lt (measure_lt_top _ _))
  let μ : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict K, ⟨by rw [restrict_apply_univ]; exact hK⟩⟩
  have ht₁ : Tendsto (fun j => (π j).map Prod.fst) l (𝓝 (ν.map Prod.fst)) :=
    ((FiniteMeasure.continuous_map continuous_fst).tendsto ν).comp ht
  have ht₂ : Tendsto (fun j => (π j).map Prod.snd) l (𝓝 (ν.map Prod.snd)) :=
    ((FiniteMeasure.continuous_map continuous_snd).tendsto ν).comp ht
  have h₁ : ν.map Prod.fst = μ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    refine tendsto_nhds_unique_of_eventuallyEq
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht₁ f)
      ((restricted_test_of_symmDiff hk hs hK.ne
        (fun j => (hfs j).symm.trans_ne (measure_lt_top _ _).ne) hd f).mono_left hl)
      (Eventually.of_forall fun j => ?_)
    change (∫ x, f x ∂(π j).toMeasure.map Prod.fst) = _
    rw [(hπ j).2.1]
  have h₂ : ν.map Prod.snd = (π 0).map Prod.snd :=
    tendsto_nhds_unique_of_eventuallyEq ht₂ tendsto_const_nhds
      (Eventually.of_forall fun j =>
        FiniteMeasure.toMeasure_injective ((hπ j).2.2.trans (hπ 0).2.2.symm))
  exact ⟨ν.2,congrArg FiniteMeasure.toMeasure h₁,
    (congrArg FiniteMeasure.toMeasure h₂).trans (hπ 0).2.2⟩

/-- A single refinement and limiting coupling, chosen without reference
to a test function or any transport cost. -/
theorem varying_plans_cluster (hD : IsCompact D) (hk : MeasurableSet K)
    (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hπ : ∀ j, Model.coupling (S j) E (π j)) :
    ∃ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot ∧ l ≤ atTop ∧ Tendsto π l (𝓝 ν) ∧ Model.coupling K E ν := by
  obtain ⟨l,ν,hne,hl,ht⟩ :=
    varying_plans_refinement (varying_plans_tight hD hsub hπ) hπ
  exact ⟨l,ν,hne,hl,ht,varying_plans_limit hk hs hd hπ hl ht⟩

end Crossing.Contact
end
