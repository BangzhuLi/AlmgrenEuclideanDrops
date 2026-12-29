module

public import Frontier.CalibratedFailure
public import Frontier.WeakWitness

@[expose] public section

/-! The same graph produces a global Lipschitz inverse extension and the
actual inverse boundary tests, with a constant uniform in the index. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

namespace CalibratedFailure

def chart (h : CalibratedFailure g v K E S d η ε) (j : ℕ) : Model.X n → Model.X n :=
  slope (envelope (S j)) (h.graph j).u (h.graph j).δ

theorem exists_inverse (h : CalibratedFailure g v K E S d η ε) :
    ∃ T : ℕ → Model.X n → Model.X n, (∀ j, LipschitzWith (extensionScale n h.r) (T j)) ∧
      (∀ j, LeftInvOn (T j) (h.chart j) (S j)) ∧
      ∀ j, BoundaryInverse (S j) (E j) h.r (d j)
        (fun y => T j (gradient (h.graph j).ψ y) - y)
        (fun y => (h.graph j).J (T j (gradient (h.graph j).ψ y)))
        (fun y => inverseCost (gradient (h.graph j).ψ y) ((h.graph j).U y))
        (h.graph j).ψ := by
  choose T ht hi hb using fun j =>
    boundary_inverse_on_graph (h.failure.body j) (h.outer j)
      (h.failure.bounded j) (h.failure.target j).2.1
      (h.graph j).lip (h.graph j).supports (h.graph j).positive (h.graph j).unit
      (h.graph j).transport (h.graph j).defect (h.graph j).total
  exact ⟨T,ht,hi,hb⟩

end CalibratedFailure
end Crossing.Contact
end
