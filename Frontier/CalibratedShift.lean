module

public import Frontier.CalibratedFailure
public import Frontier.CollarInverse

@[expose] public section

/-! The aligned collar estimate gives one common constant and actual
minimizing translations along an unbounded collection of indices.
No division by a defect or by a displacement is used. -/
open Set Filter MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

namespace CalibratedFailure

def forward (h : CalibratedFailure g v K E S d η ε) (j : ℕ) : Model.X n → Model.X n :=
  gradient (h.graph j).Φ ∘ slope (envelope (S j)) (h.graph j).u (h.graph j).δ

theorem forward_measurable (h : CalibratedFailure g v K E S d η ε) (j : ℕ) :
    AEMeasurable (h.forward j) (volume.restrict (S j)) :=
  (transport_backward_support (h.failure.body j).1.measurableSet (h.graph j).transport).1

theorem forward_push (h : CalibratedFailure g v K E S d η ε) (j : ℕ) :
    (volume.restrict (S j)).map (h.forward j) = volume.restrict (E j) :=
  (h.graph j).transport.push

theorem trunc_of_frequent (h : CalibratedFailure g v K E S d η ε)
    {b B C M : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hdata : ∃ᶠ j in atTop, HasAlignedCollarData (S j) (h.forward j) (d j) b B C M) :
    ∃ L : ℝ, 0 < L ∧ ∃ᶠ j in atTop, ∃ u : Model.X n,
      (∀ w : Model.X n, (∫ x in S j, min 1 (‖h.forward j x-x-u‖ ^ 2)) ≤
        ∫ x in S j, min 1 (‖h.forward j x-x-w‖ ^ 2)) ∧
      (∫ x in S j, min 1 (‖h.forward j x-x-u‖ ^ 2)) ≤ L * d j := by
  let L := max 1 (collarTruncBound b B C M)
  refine ⟨L,lt_of_lt_of_le one_pos (le_max_left _ _),hdata.mono ?_⟩
  intro j hj
  obtain ⟨t,a,X,F,V,W,q,hV,hp,hi,hc,hd,hbd,hpos,htest,hmi,hm⟩ := hj
  have hy : AEMeasurable (fun x => h.forward j x + t) (volume.restrict (S j)) :=
    (h.forward_measurable j).add aemeasurable_const
  have hd0 := (h.failure.bounds j).1
  obtain ⟨u,hmin,hu⟩ := collar_trunc_minimum (h.failure.body j).1.measure_ne_top
    hV hy hp hi hc hb hB hd0 hd hbd hpos htest hmi hm (-t)
  simp only [add_neg_cancel_right] at hmin hu
  exact ⟨u,hmin,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd0)⟩

end CalibratedFailure
end Crossing.Contact
end
