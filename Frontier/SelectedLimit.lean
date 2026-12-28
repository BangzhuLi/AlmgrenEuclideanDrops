import Frontier.SelectedCharts
import Frontier.VaryingTransport
import Frontier.ConvexFirstMoment

/-! The same minimizing subsequence works for every target.
Graph costs are bounded above for every sequence of transport maps.
Neither optimality nor differentiability of the maps is used here. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g k : Model.X n → ℝ} {v R : ℝ}
  {f : ℕ → Model.X n → ℝ} {S : ℕ → Set (Model.X n)} {K E : Set (Model.X n)} {φ : ℕ → ℕ}

structure FixedTargetLimit (g : Model.X n → ℝ) (K E : Set (Model.X n))
    (f : ℕ → Model.X n → ℝ) (S : ℕ → Set (Model.X n)) : Prop where
  attained : ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
    Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
      ∫ z, Model.linearCost g z ∂π
  plans : ∀ π : ℕ → FiniteMeasure (Model.X n × Model.X n),
    (∀ j, Model.coupling (S j) E (π j)) →
    IsTightMeasureSet (Set.range fun j => (π j).toMeasure) ∧
    (∀ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot → l ≤ atTop → Tendsto π l (𝓝 ν) →
      Model.coupling K E ν ∧
      Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure) l
        (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      planDeficit (f j) (S j) E (π j).toMeasure ≤ Model.gap g K E + ε) ∧
    limsup (fun j => planDeficit (f j) (S j) E (π j).toMeasure) atTop ≤ Model.gap g K E
  graphs : ∀ T : ℕ → Model.X n → Model.X n,
    (∀ j, AEMeasurable (T j) (volume.restrict (S j))) →
    (∀ j, (volume.restrict (S j)).map (T j) = volume.restrict E) →
    limsup (fun j => graphDeficit (f j) (S j) E (T j)) atTop ≤ Model.gap g K E

theorem SelectedBodies.fixed_target (h : SelectedBodies g v f S φ K R)
    (hg : Model.potential g) (he : Model.finitePerimeter E)
    (hv : volume E = ENNReal.ofReal v) (hi : IntegrableOn id E) :
    FixedTargetLimit g K E (f ∘ φ) (S ∘ φ) := by
  have hv' := hv.trans h.minimal.2.1.symm
  have hc : ∀ j, ContDiff ℝ 2 ((f ∘ φ) j) :=
    fun j => (h.smoothing.uniform (φ j)).2.1.of_le (by norm_num)
  have hf : ∀ j, ConvexOn ℝ univ ((f ∘ φ) j) :=
    fun j => uniform_convex (h.smoothing.uniform (φ j))
  have hs : ∀ j, IsCompact ((S ∘ φ) j) := fun j => (h.approximants (φ j)).1.1.1
  have hsub : ∀ j, (S ∘ φ) j ⊆ closedBall 0 R := fun j => h.outer (φ j)
  have hu : ∀ r, TendstoUniformlyOn (f ∘ φ) g atTop (closedBall 0 r) := by
    intro r
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact h.subsequence.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (h.smoothing.values r) ε hε)
  refine ⟨gap_attained_first_moment hg.1 h.minimal.1.1 he.1 hv' hi,?_,?_⟩
  · intro π hπ
    exact varying_transport_limit h.radius.le h.minimal.1 h.enclosed hs hsub h.difference
      h.perimeter he hv' hi hg.1 hf hc hu hπ
  · intro T hy ht
    apply varying_graph_deficit_limsup (isCompact_closedBall 0 R) h.minimal.1 he hv' hi
      hg.1 hf hs hsub h.difference h.perimeter hy ht
    intro l ν _ hl hlim hν
    exact varying_transport_cost h.radius.le h.minimal.1.1 h.enclosed hs hsub he.1 hi
      hg.1 hf hc hu (fun j => finiteGraphPlan_coupling (hs j) (hy j) (ht j)) l ν hl hlim hν

end Crossing.Contact
end
