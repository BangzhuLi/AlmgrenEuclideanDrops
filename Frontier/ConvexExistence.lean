module

public import Frontier.Radius
public import Frontier.TightBodies
public import Frontier.ConvexSelection
public import Frontier.HausdorffVolume
public import Frontier.MinSequence

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- Existence in the whole convex class. No boundary regularity or
stationarity is assumed, and the potential need not be smooth. -/
theorem exists_convex_min (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) (hg : Model.potential g) :
    ∃ K, Model.convexMin g v K ∧ Model.energy g K < ⊤ := by
  obtain ⟨B,hB,hvB,_,C,hC⟩ := exists_convex_competitor hn hv hg
  have hm : Measurable g := (continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)).measurable
  obtain ⟨R,_,hR⟩ := potential_body_bound hg hv C
  have hh : ∃ K, Model.convexMin g v K ∧ Model.energy g K ≤ (C : EReal) := by
    refine convex_min_of_sublevel hm ⟨B,hB,hvB,hC.le⟩ ?_
    intro E hE hV he
    have hb (j : ℕ) := hR _ (hE j) (hV j) (he j)
    have hnE (j : ℕ) : (E j).Nonempty :=
      (hE j).2.2.mono interior_subset
    obtain ⟨φ,K,hφ,_,hk,hck,_,ha⟩ := convex_selection (isCompact_closedBall _ _) hnE
      (fun j => (hE j).1) (fun j => (hE j).2.1) hb
    obtain ⟨hK, hvol, hd, _⟩ := body_of_approximation (E := fun j => E (φ j)) hk hck
      (fun j => (hE (φ j)).1) (fun j => hnE (φ j)) (fun j => (hE (φ j)).2.1)
      hv (fun j => hV (φ j)) ha
    exact ⟨φ,K,hφ,hK,hvol,hd⟩
  obtain ⟨K,hK,hk⟩ := hh
  exact ⟨K,hK,hk.trans_lt (EReal.coe_lt_top C)⟩

end Crossing.Contact
end
