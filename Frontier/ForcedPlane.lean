import Frontier.ForcedSubsequence
import Frontier.CalibratedChord
import Frontier.ChordPlane

/-! Exact obstruction for the Bregman-corrected inequality.
No boundary regularity of a competitor and no a priori information
about the transport maps are required from the user of these results. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem no_rate_iff_boundary_escape
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ↔
    ∃ C E S d η ε, 0 < C ∧ (∀ j, QuadraticSupport (S j) C) ∧
      ∃ h : CalibratedFailure g v K E S d η ε, BoundaryEscape h := by
  constructor
  · intro h
    obtain ⟨C,E,S,d,η,ε,hC,⟨ha⟩,hs⟩ :=
      calibrated_chord_failure_of_no_constant hn hv hg hm hc hq h
    exact ⟨C,E,S,d,η,ε,hC,hs,ha,ha.boundary_escape (by omega) hv hg hm hC hs⟩
  · rintro ⟨C,E,S,d,η,ε,hC,hs,h,_⟩ ⟨b,hb,hbound⟩
    obtain ⟨j,hj⟩ := (h.failure.small.eventually (gt_mem_nhds hb)).exists
    have he := h.failure.target j
    have hb' := hbound (E j) he.2.1.1 he.2.2
    have hle := h.failure.gap j
    rw [h.failure.width] at hle
    have hlt := hle.trans_le (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _))
    have hfin : Model.energy g (E j) < ⊤ := by
      rw [energy_eq_real_bounded he.2.1 (h.failure.bounded j) hg]
      exact EReal.coe_lt_top _
    exact hlt.not_ge ((energy_asymmetry_iff_gap hg hm.1.1 (convex_min_global hn hv hg hm).1.2.1
      he.2.1 (he.2.2.trans hm.2.1.symm) hfin).mp hb')

theorem plane_no_rate_iff_boundary_escape
    {g : Model.X 2 → ℝ} {K : Set (Model.X 2)}
    (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K) :
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ↔
    ∃ C E S d η ε, 0 < C ∧ (∀ j, QuadraticSupport (S j) C) ∧
      ∃ h : CalibratedFailure g v K E S d η ε, BoundaryEscape h := by
  obtain ⟨c,hc,hq⟩ := convex_min_plane_quadratic hv hg hm
  exact no_rate_iff_boundary_escape (by decide) hv hg hm hc hq

end Crossing.Contact
end
