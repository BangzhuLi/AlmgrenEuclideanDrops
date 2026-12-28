import Frontier.SelectedBodies
import Frontier.SignedChartLimit

/-! Local C² convergence and pressure for the actual selected bodies.
The limit may be a translate of any preselected minimizing body. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g k : Model.X n → ℝ} {v R : ℝ}
  {f : ℕ → Model.X n → ℝ} {S : ℕ → Set (Model.X n)} {K : Set (Model.X n)} {φ : ℕ → ℕ}

theorem SelectedBodies.charts (h : SelectedBodies g v f S φ K R)
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ClassicalChartLimit K (S ∘ φ) g (f ∘ φ) := by
  refine classical_chart_limit_of_majorant hn hv hg h.minimal
    (fun j => uniform_potential (h.smoothing.uniform (φ j)))
    (fun j => (h.approximants (φ j)).1)
    (fun j => h.smoothing.majorant (φ j)) (fun j => h.outer (φ j)) ?_ h.hausdorff
  intro B
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact h.subsequence.tendsto_atTop.eventually
    (Metric.tendstoUniformlyOn_iff.mp (h.smoothing.values B) ε hε)

/-- In all dimensions and for every kernel, a single choice before any
transport target has both the approximation and the chart conclusions. -/
theorem dropApprox_chart_selection (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : DropKernel k) :
    ∃ S φ K R, SelectedBodies g v (dropApprox k g) S φ K R ∧
      ClassicalChartLimit K (S ∘ φ) g (dropApprox k g ∘ φ) := by
  obtain ⟨S,φ,K,R,h⟩ := dropApprox_selection hn hv hg hk
  exact ⟨S,φ,K,R,h,h.charts hn hv hg⟩

theorem exists_converging_drop_charts (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) :
    ∃ k, DropKernel k ∧ ∃ S φ K R, SelectedBodies g v (dropApprox k g) S φ K R ∧
      ClassicalChartLimit K (S ∘ φ) g (dropApprox k g ∘ φ) := by
  obtain ⟨k,hk⟩ := exists_dropKernel n
  exact ⟨k,hk,dropApprox_chart_selection hn hv hg hk⟩

end Crossing.Contact
end
