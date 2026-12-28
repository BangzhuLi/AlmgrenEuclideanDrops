import Frontier.SelectedLimit
import Frontier.TruncatedMinimum

/-! Move a signed graph bound through its unnormalized plan without
deducing eventual estimates from a conditionally complete limsup. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {Y : ℕ → Model.X n → Model.X n} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}

theorem FixedTargetLimit.graph_eventually (h : FixedTargetLimit g K E f S)
    (he : MeasurableSet E) (hi : IntegrableOn id E)
    (hs : ∀ j, IsCompact (S j)) (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hy : ∀ j, AEMeasurable (Y j) (volume.restrict (S j)))
    (hp : ∀ j, (volume.restrict (S j)).map (Y j) = volume.restrict E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, graphDeficit (f j) (S j) E (Y j) ≤ Model.gap g K E + ε := by
  let π := fun j => finiteGraphPlan (hs j) (Y j)
  have hπ j : Model.coupling (S j) E (π j) := finiteGraphPlan_coupling (hs j) (hy j) (hp j)
  filter_upwards [(h.plans π hπ).2.2.1 ε hε] with j hj
  rw [← planDeficit_eq_graph (hs j) he hi (hf j) (hy j) (hp j)]
  exact hj

namespace Alignment

def planCost (μ : Measure (Model.X n × Model.X n)) (t : Model.X n) : ℝ :=
  ∫ z, min 1 (‖z.2-z.1-t‖ ^ 2) ∂μ

theorem planCost_graph (hk : IsCompact K) {T : Model.X n → Model.X n}
    (hT : AEMeasurable T (volume.restrict K)) (t : Model.X n) :
    planCost (finiteGraphPlan hk T).toMeasure t = ∫ x in K, min 1 (‖T x-x-t‖ ^ 2) := by
  have hm : AEMeasurable (fun x => (x,T x)) (volume.restrict K) :=
    measurable_id.aemeasurable.prodMk hT
  have hc : Continuous (fun z : Model.X n × Model.X n => min 1 (‖z.2-z.1-t‖ ^ 2)) := by fun_prop
  exact integral_map hm hc.aestronglyMeasurable

end Alignment
end Crossing.Contact
end
