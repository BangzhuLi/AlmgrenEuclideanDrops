import Frontier.BregmanFirstMoment
import Frontier.StationaryBalance
import Frontier.StationaryShape

/-! R53 rough27, simultaneous transport and shape costs in the
noncoercive stationary case. A first moment is part of the target
hypotheses throughout. No coercive completion on the target is used. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g f : Model.X n → ℝ} {a : ℝ}

/-- Finite energy of a potential bounded below suffices to recover
integrability, independently of any growth at infinity. -/
theorem integrableOn_of_energy_lt_top_bddBelow (hg : Continuous g) (hb : BddBelow (range g))
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hfin : Model.energy g E < ⊤) :
    IntegrableOn g E := by
  let c := sInf (range g)
  have hp : ∀ᵐ x ∂volume.restrict E, 0 ≤ g x - c :=
    Eventually.of_forall fun x => sub_nonneg.mpr (csInf_le hb (mem_range_self x))
  have hl : (∫⁻ x in E, ENNReal.ofReal (g x - c)) < ⊤ := by
    by_contra! htop
    change (Model.perimeter E : EReal) + ((∫⁻ x in E, ENNReal.ofReal (g x - c)) : EReal) +
      ((c * (volume E).toReal : ℝ) : EReal) < ⊤ at hfin
    rw [top_unique htop,EReal.coe_ennreal_top,← EReal.coe_ennreal_toReal he.2.ne,
      EReal.coe_add_top,EReal.top_add_coe] at hfin
    exact lt_irrefl _ hfin
  have hi : IntegrableOn (fun x => g x - c) E :=
    ⟨(hg.sub continuous_const).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr hl⟩
  have hc : IntegrableOn (fun _ => c) E := integrableOn_const hv
  have heq : (fun x => g x - c + c) = g := funext fun x => sub_add_cancel (g x) c
  rw [← heq]
  exact hi.add hc

/-- Noncoercive version of the exact energy identity. The first moment
is explicit and is not inferred from the finiteness of the energy. -/
theorem energy_gap_identity_of_first_moment (hg : ConvexOn ℝ univ g)
    (hb : BddBelow (range g)) (hk : IsCompact K) (hK : Model.finitePerimeter K)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hi : IntegrableOn id E) (hfin : Model.energy g E < ⊤) :
    Model.energy g K + (Model.bregman g K E : EReal) + (Model.gap g K E : EReal) =
      Model.energy g E := by
  have hc := hg.locallyLipschitz.continuous
  have hm := hv.trans_ne hk.measure_ne_top
  have hj := integrableOn_of_energy_lt_top_bddBelow hc hb he hm hfin
  have hx : IntegrableOn g K := hc.continuousOn.integrableOn_compact hk
  obtain ⟨π,hπ,hl,hgap,_,heq⟩ := gap_bregman_attained_first_moment hg hk he.1 hv hi hj
  have hcost := (integral_bregmanCost hπ hx hj hl).2
  have hnn := integral_nonneg_of_ae (coupling_bregman_nonneg hg hπ)
  rw [energy_eq_real hK hk.measure_ne_top hb hx,energy_eq_real he hm hb hj,heq,
    ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hnn,
    ← EReal.coe_add,← EReal.coe_add,EReal.coe_eq_coe_iff]
  linarith only [hgap,hcost]

/-- A single coefficient works for the gap and the simultaneous energy
bound on all finite-perimeter, equal-volume, finite-first-moment sets. -/
theorem stationary_square_budget (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → C * (Model.asymmetry K E)^2 ≤ Model.gap g K E ∧
        Model.energy g K + (Model.bregman g K E : EReal) +
          ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  obtain ⟨C,hC,hbound⟩ := stationary_square_gap hn hg hc h
  have hb := stationary_bddBelow (by omega) hg hc h
  refine ⟨C,hC,?_⟩
  intro E he hv hi
  have hlo := hbound E he hv hi
  refine ⟨hlo,?_⟩
  rcases eq_or_lt_of_le (le_top : Model.energy g E ≤ ⊤) with ht | hf
  · exact le_top.trans_eq ht.symm
  rw [← energy_gap_identity_of_first_moment hc hb h.1.1 (geometric_finite_perimeter h) he hv hi hf]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hlo)

end Crossing.Contact
end
