import Frontier.ReducedPassage
import Frontier.ReducedLayer
import Frontier.SelectedLayer
import Frontier.CompleteSelection

/-! Paper I. Gauss-Green with the variation measure, one-sided
Hausdorff control and the same limiting four-term estimate. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact LiMath.Analysis

theorem reduced_boundary_control {n : ℕ} {E : Set (Model.X n)}
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    MeasurableSet (reducedBoundary E) ∧ Measurable (outerNormal E) ∧
    (∀ x ∈ reducedBoundary E, ‖outerNormal E x‖ = 1 ∧
      Tendsto (exteriorRatio E x) (𝓝[>] 0) (𝓝 (outerNormal E x))) ∧
    IsPerimeterMeasure E (indicatorGradient E).variation ∧
    (indicatorGradient E).variation.restrict (reducedBoundary E) =
      (indicatorGradient E).variation ∧
    (indicatorGradient E).variation ≪
      (Measure.hausdorffMeasure ((n-1:ℕ) : ℝ)).restrict (reducedBoundary E) ∧
    ∀ V : Model.X n → Model.X n, ContDiff ℝ 1 V →
      (∃ B, ∀ x, ‖V x‖ ≤ B) → IntegrableOn (traceDiv V) E volume →
      (∫ x in E, traceDiv V x) =
        ∫ x in reducedBoundary E, inner ℝ (outerNormal E x) (V x)
          ∂(indicatorGradient E).variation := by
  have h := isPerimeterNormal_outerNormal hn he hv
  refine ⟨h.borel he,h.measurable,fun x hx =>
    ⟨(reduced_normal_limit hx).1,exteriorRatio_limit hn he hv hx⟩,
    ?_,?_,reduced_variation_ac hn he hv,?_⟩
  · rw [indicatorGradient_variation hn he hv]
    exact h.localMass
  · rw [indicatorGradient_variation hn he hv]
    exact h.concentrated he
  · intro V hd hb hi
    rw [indicatorGradient_variation hn he hv]
    exact gauss_reduced_perimeter hn he hv hd hb hi

theorem limiting_layer_reduced {n : ℕ} {v : ℝ} {g : Model.X n → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ k, DropKernel k ∧ ∃ S χ K R, SelectedBodies g v (dropApprox k g) S χ K R ∧
      Model.minimizer g v K ∧
      ClassicalChartLimit K (S ∘ χ) g (dropApprox k g ∘ χ) ∧
      HasReducedLimitLayer g K v := by
  obtain ⟨k,hk⟩ := exists_dropKernel n
  obtain ⟨S,χ,K,R,_,h,hm,hl,_⟩ := selected_with_original_jets hn hv hg hk
  exact ⟨k,hk,S,χ,K,R,h,hm,hl,(h.limit_layer hn hv hg).reduced (by omega)⟩

end Crossing.Papers.EuclideanDrops
end
