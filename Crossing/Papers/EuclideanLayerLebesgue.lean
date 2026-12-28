import Frontier.LayerLebesgue
import Crossing.Papers.EuclideanLayerAll

/-! The only geometric boundary in the weight is that of the canonical
body. The competitor in the coupling can be any Lebesgue representative. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
variable {n : ℕ} {g : Model.X n → ℝ} {v : ℝ}

theorem limiting_layer_lebesgue (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Set (Model.X n), Model.body J →
      Model.minimizer g v J →
      ∀ E : Set (Model.X n), NullMeasurableSet E volume → Model.perimeter E < ⊤ →
        volume E = ENNReal.ofReal v → IntegrableOn id E →
        ∃ π t, LayerWitness g J E C π t := by
  obtain ⟨C,hC,h⟩ := limiting_layer_all_bodies hn hv hg
  exact ⟨C,hC,fun J hj hm _ he => (h J hj hm).lebesgue_target he⟩

end Crossing.Papers.EuclideanDrops
end
