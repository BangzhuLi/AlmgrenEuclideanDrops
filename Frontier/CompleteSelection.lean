import Frontier.OriginalFixedLimit
import Frontier.McCannCores
import Frontier.GlobalDrops
import Frontier.GapRigidity

/-! Selection before the target, then the whole paired sequence, with
the true inverse derivative and both deficit bounds on the same graphs. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {g k : Model.X n → ℝ}
  {v R : ℝ} {f : ℕ → Model.X n → ℝ} {S : ℕ → Set (Model.X n)} {χ : ℕ → ℕ}

theorem selected_with_original_jets (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : DropKernel k) :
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
  obtain ⟨S,χ,K,R,h,hchart⟩ := dropApprox_chart_selection hn hv hg hk
  obtain ⟨L,u,hu,hl⟩ := h.original_pairs hn hg
  refine ⟨S,χ,K,R,u,h,convex_min_global hn hv hg h.minimal,hchart,
    fun j => ⟨(hu j).2.1,⟨L j,(hu j).1⟩,(hu j).2.2⟩,?_⟩
  intro E he hE hi
  have ha : Model.adm v E := ⟨hv,he,hE⟩
  obtain ⟨hp,hf⟩ := hl E he hE hi
  refine ⟨hp,hf,?_,gap_nonneg_first_moment hn hv hg h.minimal ha hi,
    gap_zero_iff_translate hn hv hg h.minimal ha hi⟩
  intro j φ H U D p hpair
  have hx := stationary_geometry (h.approximants (χ j)).2
  obtain ⟨c,hc,hd⟩ := geometric_support_gap_of_stationary hx
  have hsc := strict_of_support_gap hx.1.1.isClosed hx.1.2.1 hx.1.2.2 hc hd
  exact ZeroScalePair.original (by omega) hx.1 (hu j).2.1 (hu j).1 hsc hpair

end Crossing.Contact
end
