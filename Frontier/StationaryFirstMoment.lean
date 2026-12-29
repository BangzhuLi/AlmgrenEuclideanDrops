module

public import Frontier.ConvexFirstMoment
public import Frontier.ProfileTransfer
public import Frontier.EuclideanComparison

@[expose] public section

/-! Paper I, the stationary comparison with a finite first moment.
The conclusion concerns transport plans. It does not assert that an
optimizer is induced by a map, or yield the quadratic deficit. -/

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

/-- Extend the bounded stationary comparison to arbitrary equal-volume
finite-perimeter targets of finite first moment. The norm-based
replacements preserve mass, with no integrability requirement on g at E. -/
theorem stationary_gap_nonneg_first_moment (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    0 ≤ Model.gap g K E := by
  have hk : IsCompact K := h.1.1
  have hp : 0 < volume K := measure_pos_of_nonempty_interior volume h.1.2.2
  have he : Model.adm (volume K).toReal E :=
    ⟨ENNReal.toReal_pos hp.ne' hk.measure_lt_top.ne, hf,
      hm.trans (ENNReal.ofReal_toReal hk.measure_lt_top.ne).symm⟩
  refine gap_profile_of_bounded hn hc hk (ENNReal.ofReal_toReal hk.measure_lt_top.ne).symm
    (f := fun _ => 0) continuous_const ?_ he hi
  intro F hF hb
  have hm' : volume F = volume K :=
    hF.2.2.trans (ENNReal.ofReal_toReal hk.measure_lt_top.ne)
  obtain ⟨π,hπ,_,hgood⟩ := comparison_from_stationary_geometry
    (by omega) hg (hc.subset (subset_univ K) h.1.2.1) h hb hF.2.1 hm'
  have hj : IntegrableOn id F :=
    (continuous_id.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
  exact hgood.trans ((gap_le_iff_forall_couplings hc hk hF.2.1.1 hm' hj).mp le_rfl π hπ)

/-- An actual finite-first-moment coupling realizes the nonnegative
stationary gap. This also gives the stronger value identity in addition
to the old bounded-target inequality. -/
theorem comparison_from_stationary_geometry_first_moment (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 ≤ Model.gap g K E ∧
      Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨π,hπ,hj,heq⟩ := gap_attained_first_moment hc h.1.1 hf.1 hm hi
  exact ⟨π,hπ,hj,stationary_gap_nonneg_first_moment hn hg hc h hf hm hi,heq⟩


end Crossing.Contact
end
