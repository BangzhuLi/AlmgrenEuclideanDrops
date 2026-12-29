module

public import Frontier.CalibratedShift
public import Frontier.WeakStationaryFamily

@[expose] public section

/-! The actual graph sequence from a failed square estimate supplies all
the hypotheses for the stationary alignment argument except the common
quadratic support constant. The constant is independent of the index. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

namespace CalibratedFailure

theorem frequent_aligned (h : CalibratedFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (S j) p w → ∀ y ∈ S j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)) :
    ∃ b B C M : ℝ, 0 < b ∧ 0 ≤ B ∧ ∃ᶠ j in atTop,
      HasAlignedCollarData (S j) (h.forward j) (d j) b B C M := by
  have hη (j) := (h.failure.bounds j).1.trans (h.failure.bounds j).2.le
  exact frequent_aligned_stationary (S := S) (E := E) (f := h.q)
    (b₀ := fun _ => surfacePressure K g) (A := 1)
    (u := fun j => (h.graph j).u) (δ := fun j => (h.graph j).δ)
    (L₀ := fun j => (h.graph j).L) (L := fun j => (h.graph j).C)
    (R := fun j => (h.graph j).R) (φ := fun j => (h.graph j).φ)
    (Φ := fun j => (h.graph j).Φ) (ψ := fun j => (h.graph j).ψ)
    (H := fun j => (h.graph j).V) (U := fun j => (h.graph j).U)
    (J := fun j => (h.graph j).J) hn hv hg hm h.stationary h.failure.limit hη
    h.failure.lower h.failure.upper (fun j => (h.graph j).supports)
    (fun j => ⟨(h.graph j).positive,(h.graph j).unit⟩) h.scale_limit
    (fun j => (h.graph j).transport) h.failure.target h.failure.perimeter h.failure.loss
    (fun j => (h.graph j).lip) h.failure.bounded (fun j => (h.graph j).defect)
    (fun j => (h.graph j).total) h.convex h.bound h.outer h.apos h.inball hc hch
    (fun j => (h.graph j).cost.trans (h.unit j))

/-- The translation minimizes the actual truncated cost. The same index,
target, source and graph occur in this estimate and the alignment. -/
theorem frequent_trunc (h : CalibratedFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (S j) p w → ∀ y ∈ S j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)) :
    ∃ L : ℝ, 0 < L ∧ ∃ᶠ j in atTop, ∃ u : Model.X n,
      (∀ w : Model.X n, (∫ x in S j, min 1 (‖h.forward j x-x-u‖ ^ 2)) ≤
        ∫ x in S j, min 1 (‖h.forward j x-x-w‖ ^ 2)) ∧
      (∫ x in S j, min 1 (‖h.forward j x-x-u‖ ^ 2)) ≤ L * d j := by
  obtain ⟨_,_,_,_,hb,hB,hdata⟩ := h.frequent_aligned hn hv hg hm hc hch
  exact h.trunc_of_frequent hb hB hdata

end CalibratedFailure
end Crossing.Contact
end
