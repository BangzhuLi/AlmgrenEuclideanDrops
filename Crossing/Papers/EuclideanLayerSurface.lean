import Crossing.Papers.EuclideanLayers
import Frontier.LayerSurface

/-! Paper I, selected-family conclusion in Euclidean surface measure. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
/-- Paper I, Corollary 11.2. The same alignment and plan satisfy all
four estimates. The constant is chosen independently of the target. -/
theorem limiting_layer_surface {n : ℕ} {v : ℝ} {g : Model.X n → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ k, DropKernel k ∧ ∃ S χ K R, SelectedBodies g v (dropApprox k g) S χ K R ∧
      Model.minimizer g v K ∧
      ClassicalChartLimit K (S ∘ χ) g (dropApprox k g ∘ χ) ∧
      HasLayerLaw g K v reducedSurface := by
  obtain ⟨k,hk,S,χ,K,R,hS,hK,hL,H⟩ := limiting_layer hn hv hg
  exact ⟨k,hk,S,χ,K,R,hS,hK,hL,H.surface (by omega)⟩

end Crossing.Papers.EuclideanDrops
end
