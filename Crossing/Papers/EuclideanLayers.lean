import Frontier.SelectedLayer
import Frontier.CompleteSelection

/-! Paper I, limiting plan with the variational perimeter measure.
The minimizing variable in the nested assertion is the translation.
No optimality of the limiting transport plan is asserted. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem limiting_layer {n : ℕ} {v : ℝ} {g : Model.X n → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ k, DropKernel k ∧ ∃ S χ K R, SelectedBodies g v (dropApprox k g) S χ K R ∧
      Model.minimizer g v K ∧
      ClassicalChartLimit K (S ∘ χ) g (dropApprox k g ∘ χ) ∧
      HasLimitLayer g K v := by
  obtain ⟨k,hk⟩ := exists_dropKernel n
  obtain ⟨S,χ,K,R,_,h,hm,hl,_⟩ := selected_with_original_jets hn hv hg hk
  exact ⟨k,hk,S,χ,K,R,h,hm,hl,h.limit_layer hn hv hg⟩

end Crossing.Papers.EuclideanDrops
end
