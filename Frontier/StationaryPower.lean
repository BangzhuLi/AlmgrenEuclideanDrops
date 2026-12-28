import Frontier.StationaryMajorant
import Frontier.LocalShear

/-! Paper I §11.2, final sentence. The local obstruction holds at a
stationary source for an arbitrary globally convex C² potential,
including a noncoercive one. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g f : Model.X n → ℝ} {a : ℝ}

theorem stationary_gap_le_energy_compact (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hE : Model.body E) (hv : volume E = volume K) :
    0 ≤ Model.gap g K E ∧ Model.energy g K + (Model.gap g K E : EReal) ≤ Model.energy g E := by
  have hp : Model.finitePerimeter E := ⟨hE.1.measurableSet,body_perimeter_lt_top hE⟩
  have hi : IntegrableOn g K := hg.continuous.continuousOn.integrableOn_compact h.1.1
  have hj : IntegrableOn g E := hg.continuous.continuousOn.integrableOn_compact hE.1
  have hb := stationary_bddBelow (by omega) hg hc h
  obtain ⟨π,hπ,hl,hnn,heq⟩ := comparison_from_stationary_geometry_first_moment hn hg hc h hp hv
    (continuous_id.continuousOn.integrableOn_compact hE.1)
  refine ⟨hnn,?_⟩
  have hh := (integral_bregmanCost hπ hi hj hl).2
  have hnn' := integral_nonneg_of_ae (coupling_bregman_nonneg hc hπ)
  rw [energy_eq_real (geometric_finite_perimeter h) h.1.1.measure_ne_top hb hi,
    energy_eq_real hp hE.1.measure_ne_top hb hj,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only [hh,hnn',heq]

/-- For any positive exponent below two, one and the same nearby convex
body violates both proposed bounds, even with the transport term dropped
from the energy bound. All costs are for the original potential. -/
theorem stationary_local_sharp_asymmetry_exponent (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    {p c ε : ℝ} (hp : 0 < p) (hp2 : p < 2) (hC : 0 < c) (hε : 0 < ε) :
    ∃ E, Model.body E ∧ Model.finitePerimeter E ∧ volume E = volume K ∧
      volume.real (symmDiff E K) < ε ∧ IntegrableOn id E volume ∧
      Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧ 0 ≤ Model.gap g K E ∧
      Model.energy g K + (Model.gap g K E : EReal) ≤ Model.energy g E ∧
      Model.energy g E < Model.energy g K + ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
      Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨f,hf,hm,heq,_,hmono⟩ := stationary_majorant_minimizer hn hg hc h
  obtain ⟨E,hE,ha,hL,hd,ht⟩ := local_lower_power_counterexample hn hf h.1 hm hp hp2 hC hε
  have hvol := ha.2.2.trans hm.1.2.2.symm
  obtain ⟨hnn,hlo⟩ := stationary_gap_le_energy_compact hn hg hc h hE hvol
  have hfin : Model.energy f E < ⊤ := by
    rw [energy_eq_real_bounded ha.2.1 hE.1.isBounded hf]
    exact EReal.coe_lt_top _
  rw [heq] at ht
  have hu := (hmono E hE).trans_lt ht
  refine ⟨E,hE,ha.2.1,hvol,hL,continuous_id.continuousOn.integrableOn_compact hE.1,
    (hmono E hE).trans_lt hfin,hd,hnn,hlo,hu,?_⟩
  by_contra! hle
  exact hu.not_ge ((add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hle)).trans hlo)

end Crossing.Contact
end
