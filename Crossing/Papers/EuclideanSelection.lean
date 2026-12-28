import Frontier.JointLimits
import Frontier.GlobalDrops
import Frontier.GapRigidity

/-! Paper I, charts and the fixed-target plan limit along the same
selected minimizers. The inverse-loss inequalities are separate. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem selection {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
    ∃ k, DropKernel k ∧ ∃ S φ K R, SelectedBodies g v (dropApprox k g) S φ K R ∧
      Model.minimizer g v K ∧
      ClassicalChartLimit K (S ∘ φ) g (dropApprox k g ∘ φ) ∧
      ∀ E, Model.finitePerimeter E → volume E = ENNReal.ofReal v →
        IntegrableOn id E →
        FixedTargetLimit g K E (dropApprox k g ∘ φ) (S ∘ φ) ∧
        0 ≤ Model.gap g K E ∧ (Model.gap g K E = 0 ↔ Model.translate K E) := by
  obtain ⟨k,hk⟩ := exists_dropKernel n
  obtain ⟨S,φ,K,R,h,hu,hf⟩ := selected_drop_limits hn hv hg hk
  refine ⟨k,hk,S,φ,K,R,h,convex_min_global hn hv hg h.minimal,hu,?_⟩
  intro E he hE hi
  have ha : Model.adm v E := ⟨hv,he,hE⟩
  exact ⟨hf E he hE hi,gap_nonneg_first_moment hn hv hg h.minimal ha hi,
    gap_zero_iff_translate hn hv hg h.minimal ha hi⟩

end Crossing.Papers.EuclideanDrops
end
