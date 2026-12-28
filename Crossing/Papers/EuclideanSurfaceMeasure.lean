import Frontier.ReducedExact
import Frontier.FlatHausdorffBall

/-! The same dimensional normalization measures both Euclidean planes
and the reduced boundaries of all admissible sets. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact LiMath.Measure.FlatHausdorff

/-- A single normalization works for every plane and every E.
The test set T in the perimeter identity need not be measurable. -/
theorem euclidean_perimeter_representation {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℝ, 0 < a ∧
      (∀ ι : Model.X (n-1) → Model.X n, Isometry ι →
        (∀ A : Set (Model.X (n-1)),
          ENNReal.ofReal a * hausdorffMeasure ((n-1 : ℕ) : ℝ) (ι '' A) = volume A) ∧
        ∀ u r, 0 ≤ r →
          ENNReal.ofReal a * hausdorffMeasure ((n-1 : ℕ) : ℝ)
            (closedBall (ι u) r ∩ range ι) =
              ENNReal.ofReal (r^(n-1)) * volume (ball (0 : Model.X (n-1)) 1)) ∧
      ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E ≠ ⊤ →
        (indicatorGradient E).variation = perimeterMeasure E ∧
        ∀ T : Set (Model.X n), perimeterMeasure E T = ENNReal.ofReal a *
          hausdorffMeasure ((n-1 : ℕ) : ℝ) (T ∩ reducedBoundary E) := by
  refine ⟨factor (n-1),factor_pos _,?_,?_⟩
  · intro ι hι
    refine ⟨image_volume hι,?_⟩
    intro u r hr
    exact closedBall_mass hι u hr
  · intro E he hv
    refine ⟨indicatorGradient_variation hn he hv,?_⟩
    intro T
    rw [perimeter_eq_reducedSurface hn he hv,reducedSurface,Measure.smul_apply,smul_eq_mul,
      rawReducedMeasure,Measure.restrict_apply' ((isPerimeterNormal_outerNormal hn he hv).borel he)]

end Crossing.Papers.EuclideanDrops
end
