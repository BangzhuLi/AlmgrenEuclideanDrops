import Frontier.SelectedLimit

/-! Choose one approximating family and one subsequence independent of
the target. This statement includes no assertion about inverse loss. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g k : Model.X n → ℝ} {v : ℝ}

theorem selected_drop_limits (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : DropKernel k) :
    ∃ S φ K R, SelectedBodies g v (dropApprox k g) S φ K R ∧
      ClassicalChartLimit K (S ∘ φ) g (dropApprox k g ∘ φ) ∧
      ∀ E, Model.finitePerimeter E → volume E = ENNReal.ofReal v →
        IntegrableOn id E →
        FixedTargetLimit g K E (dropApprox k g ∘ φ) (S ∘ φ) := by
  obtain ⟨S,φ,K,R,h,hu⟩ := dropApprox_chart_selection hn hv hg hk
  exact ⟨S,φ,K,R,h,hu,fun _ => h.fixed_target hg⟩

end Crossing.Contact
end
