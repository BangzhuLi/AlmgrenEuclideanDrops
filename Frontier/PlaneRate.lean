module

public import Frontier.LiftedSupply
public import Frontier.LayerReduction

@[expose] public section

/-! Paper I, shape inequality. The original chord modulus is the only
extra geometric input in general dimension. There is no such additional
input in the plane, and no boundedness assumption on competitors. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem layer_slope_extension (n : ℕ) : LayerSlopeExtension n :=
  lifted_supply n

theorem square_rate_of_quadratic_support
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  exact square_rate_of_layer_extension hn hv hg hm hc hq (layer_slope_extension n)

theorem plane_square_rate
    {g : Model.X 2 → ℝ} {K : Set (Model.X 2)}
    (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  exact plane_square_rate_of_layer_extension hv hg hm (layer_slope_extension 2)

end Crossing.Contact
end
