import Frontier.MovingReference
import Frontier.MovingDistance

/-! Simultaneous moving-source limits, with the same fixed target
and its perimeter measure. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)}
  {S : ℕ → Set (Model.X n)} {u : Model.X n} {t : ℕ → Model.X n}

theorem layer_tendsto (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (he : MeasurableSet E) (hef : volume E ≠ ⊤) (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun j => layer (S j) E (t j)) atTop (𝓝 (layer K E u)) :=
  layer_tendsto_of_weight hn hk hs hhaus he hef ht
    (weight_moving_uniform hn hk hs hhaus ht).tendsto_at

theorem boundary_tendsto {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun j => boundary (S j) μ (t j)) atTop (𝓝 (boundary K μ u)) :=
  boundary_tendsto_of_weight hn hs (weight_moving_uniform hn hk hs hhaus ht).tendsto_at

end Crossing.Contact.Alignment
end
