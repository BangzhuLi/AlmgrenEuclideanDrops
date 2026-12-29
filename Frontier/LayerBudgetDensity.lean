module

public import Frontier.LayerBudget

@[expose] public section

/-! Regular density of the boundary layer test, written in the original
slope variable. The argument D differentiates the scalar slope extension. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


def layerFluxDensity (τ : Model.X n → ℝ) (y z : Model.X n) (s : ℝ)
    (D : Model.X n →L[ℝ] ℝ) (U : Model.X n →L[ℝ] Model.X n) :=
  (τ y-s)^2 * inverseCost z U +
    2*(τ y-s)*(fderiv ℝ τ y (normal z)-D (U (normal z)))

end Crossing.Contact
end
