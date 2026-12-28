import Frontier.CompleteSelection

/-! Paper I. A single selection and original unregularized transport witnesses. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact Crossing.Jacobian Crossing.Alex

theorem selection_original {n : ℕ} {v : ℝ} {g : Model.X n → ℝ} (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) :
    ∃ k, DropKernel k ∧
    ∃ S χ K R, ∃ u : ℕ → Model.X n → Model.X n,
      SelectedBodies g v (dropApprox k g) S χ K R ∧
      Model.minimizer g v K ∧
      ClassicalChartLimit K (S ∘ χ) g (dropApprox k g ∘ χ) ∧
      (∀ j, Supports (envelope (S (χ j))) (u j) (S (χ j)) ∧
        (∃ L, LipschitzOnWith L (u j) (S (χ j))) ∧
        AdmitsOriginalPair (dropApprox k g (χ j)) (S (χ j)) (u j)) ∧
      ∀ E, Model.finitePerimeter E → volume E = ENNReal.ofReal v →
        IntegrableOn id E →
        FixedTargetLimit g K E (dropApprox k g ∘ χ) (S ∘ χ) ∧
        OriginalFixedLimit g K E (dropApprox k g ∘ χ) (S ∘ χ) u ∧
        (∀ j φ H U,
          let D := S (χ j)
          let p := slope (envelope D) (u j) 0
          ZeroScalePair D E p φ H U → ∃ T, OriginalTransport D E p T φ H U) ∧
        0 ≤ Model.gap g K E ∧ (Model.gap g K E = 0 ↔ Model.translate K E) := by
  obtain ⟨k,hk⟩ := exists_dropKernel n
  exact ⟨k,hk,selected_with_original_jets hn hv hg hk⟩

end Crossing.Papers.EuclideanDrops
end
