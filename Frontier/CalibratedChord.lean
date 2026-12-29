module

public import Frontier.CalibratedFailure
public import Frontier.ChordData

@[expose] public section

/-! The support modulus is chosen once for the entire approximating
family, before a competitor or transport graph is selected. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem SquareFailure.calibrate_chord (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    ∃ C S' d', 0 < C ∧ Nonempty (CalibratedFailure g v K E S' d' η ε) ∧
      ∀ j, QuadraticSupport (S' j) C := by
  obtain ⟨C,M,hC,ha⟩ := convex_min_chord_approximation hn hv hg hm hc hq
  have hsup : SmoothSupply g K (fun A => ChordGeometry A C M) := ha
  obtain ⟨S',d',hw,hs⟩ := h.calibrate_with hn hg hm hsup
  exact ⟨C,S',d',hC,hw,fun j => (hs j).1⟩

/-- The single remaining geometric hypothesis here is imposed on the
limiting body only, never on a transport plan or on the competitors. -/
theorem calibrated_chord_failure_of_no_constant
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) :
    ∃ C E S d η ε, 0 < C ∧ Nonempty (CalibratedFailure g v K E S d η ε) ∧
      ∀ j, QuadraticSupport (S j) C := by
  obtain ⟨E,S,d,η,ε,hf⟩ := square_failure_of_no_constant hn hv hg hm h
  obtain ⟨C,S',d',hC,hw,hs⟩ := hf.calibrate_chord (by omega : 1 ≤ n) hv hg hm hc hq
  exact ⟨C,E,S',d',η,ε,hC,hw,hs⟩

end Crossing.Contact
end
