import Frontier.MovingPlanCost
import Frontier.MovingLayer

/-! Passage at one selected translation with no change of constant. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {S : ℕ → Set (Model.X n)} {K E : Set (Model.X n)}
  {Y : ℕ → Model.X n → Model.X n} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
  {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
  {u : ℕ → Model.X n} {C : ℝ}

theorem aligned_plan_limit (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (he : MeasurableSet E) (hef : volume E ≠ ⊤) (hp : volume E ≠ 0)
    (hi : IntegrableOn id E) (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hlim : FixedTargetLimit g K E f S)
    (hy : ∀ j, AEMeasurable (Y j) (volume.restrict (S j)))
    (hd : ∀ j, (volume.restrict (S j)).map (Y j) = volume.restrict E)
    (hmin : ∀ j t, cost (S j) (Y j) (u j) ≤ cost (S j) (Y j) t)
    (hC : 0 ≤ C)
    (hb : ∀ j, total (S j) E (Y j) μ (u j) ≤ C * graphDeficit (f j) (S j) E (Y j)) :
    ∃ (ν : FiniteMeasure (Model.X n × Model.X n)) (t : Model.X n),
      Model.coupling K E ν ∧ (∀ v, planCost ν.toMeasure t ≤ planCost ν.toMeasure v) ∧
      planCost ν.toMeasure t + mass K E t ^ 2 + boundary K μ t + layer K E t ≤
        C * Model.gap g K E := by
  let π := fun j => finiteGraphPlan (hs j).1 (Y j)
  have hπ j : Model.coupling (S j) E (π j) := finiteGraphPlan_coupling (hs j).1 (hy j) (hd j)
  have hpc (j) (z : Model.X n) : planCost (π j).toMeasure z = cost (S j) (Y j) z :=
    planCost_graph (hs j).1 (hy j) z
  have hm (j) (z : Model.X n) : planCost (π j).toMeasure (u j) ≤ planCost (π j).toMeasure z := by
    rw [hpc,hpc]
    exact hmin _ _
  obtain ⟨ht,hweak,_⟩ := hlim.plans π hπ
  obtain ⟨t,θ,hθ,hut⟩ := bounded_shift_subsequence hp ht hπ hm
  have htt : IsTightMeasureSet (range fun i => (π (θ i)).toMeasure) := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr (fun ε hε => ?_)
    obtain ⟨T,hT,hq⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    refine ⟨T,hT,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hq _ (mem_range_self (θ i))
  obtain ⟨l,ν,hne,hl,hν⟩ := varying_plans_refinement (π := π ∘ θ) (S := S ∘ θ)
    htt (fun i => hπ (θ i))
  have hθ' := hθ.tendsto_atTop
  have hv := (hweak (Filter.map θ l) ν inferInstance (hθ'.mono_left hl)
    (tendsto_map'_iff.mpr hν)).1
  have hv' := planCost_tendsto (S := S ∘ θ) (fun i => hπ (θ i))
    hv hν (hut.mono_left hl)
  refine ⟨ν,t,hv,fun v => ?_,?_⟩
  · exact le_of_tendsto_of_tendsto hv'
      (planCost_tendsto (S := S ∘ θ) (fun i => hπ (θ i)) hv hν (tendsto_const_nhds (x := v)))
      (Eventually.of_forall fun i => hm (θ i) _)
  have h₁ := mass_tendsto (S := S ∘ θ) hk (fun i => hs (θ i)) (hhaus.comp hθ') hef hut
  have h₂ := boundary_tendsto (S := S ∘ θ) (μ := μ) hn hk (fun i => hs (θ i)) (hhaus.comp hθ') hut
  have h₃ := layer_tendsto (S := S ∘ θ) hn hk (fun i => hs (θ i)) (hhaus.comp hθ') he hef hut
  have hx := ((hv'.add ((h₁.mono_left hl).pow 2)).add (h₂.mono_left hl)).add (h₃.mono_left hl)
  have hz : Tendsto (fun j : ℕ => C * (Model.gap g K E + 1/((j:ℝ)+1))) atTop
      (𝓝 (C * Model.gap g K E)) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (Model.gap g K E)).const_mul C
  apply ge_of_tendsto' hz
  intro j
  have hj := hlim.graph_eventually he hi (fun i => (hs i).1) hf hy hd
    (by positivity : 0 < 1 / ((j:ℝ)+1))
  apply le_of_tendsto hx
  filter_upwards [(hθ'.mono_left hl).eventually hj] with i hi'
  simpa only [total,Function.comp_apply,hpc] using
    (hb (θ i)).trans (mul_le_mul_of_nonneg_left hi' hC)

end Crossing.Contact.Alignment
end
