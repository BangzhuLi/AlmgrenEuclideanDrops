module

public import Frontier.SourceLocality
public import Frontier.StationaryFirstMoment
public import Frontier.SupportGap

@[expose] public section

/-! Reduce the stationary problem to a coercive variational problem
without changing the gap at any target. -/
open Set MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g f : Model.X n → ℝ} {a : ℝ}

/-- Local agreement of the gradients is the only link to the coercive
problem. No statement about minimizers is required from the original g. -/
theorem stationary_convex_min_completion (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hf : Model.potential f) (heq : EqOn (gradient f) (gradient g) K) :
    Model.convexMin f (volume K).toReal K := by
  have hk := h.1.1
  have hm : volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hk.measure_ne_top).symm
  refine ⟨h.1,hm,?_⟩
  intro F hF hvol
  have hFK := hvol.trans hm.symm
  have hk' : Model.finitePerimeter K := ⟨hk.measurableSet,body_perimeter_lt_top h.1⟩
  have he : Model.finitePerimeter F := ⟨hF.1.measurableSet,body_perimeter_lt_top hF⟩
  have hi : IntegrableOn id F := continuous_id.continuousOn.integrableOn_compact hF.1
  have hgap : 0 ≤ Model.gap f K F := by
    rw [gap_congr_source hk.measurableSet hF.1.measurableSet heq]
    exact stationary_gap_nonneg_first_moment hn hg hc h he hFK hi
  have hfin : Model.energy f F < ⊤ := by
    rw [energy_eq_real_bounded he hF.1.isBounded hf]
    exact EReal.coe_lt_top _
  rw [← energy_gap_identity hf hk hk' he hFK hfin]
  exact (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
    (le_add_of_nonneg_right (EReal.coe_nonneg.mpr hgap))

end Crossing.Contact
end
