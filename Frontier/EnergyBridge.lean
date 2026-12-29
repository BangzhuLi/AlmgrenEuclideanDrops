module

public import Frontier.Model
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Ordinary real-valued energies for admissible sets and bounded competitors. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}

/-- The shifted nonnegative integral in the definition recovers the usual real
energy whenever the potential is integrable. -/
theorem energy_eq_real (hf : Model.finitePerimeter K) (hv : volume K ≠ ⊤)
    (hb : BddBelow (Set.range g)) (hi : IntegrableOn g K) :
    Model.energy g K = (((Model.perimeter K).toReal + ∫ x in K, g x : ℝ) : EReal) := by
  let c := sInf (Set.range g)
  have hc : IntegrableOn (fun _ => c) K := integrableOn_const hv
  have hsub : IntegrableOn (fun x => g x - c) K := hi.sub hc
  have hnon : ∀ᵐ x ∂volume.restrict K, 0 ≤ g x - c :=
    Eventually.of_forall fun x => sub_nonneg.mpr (csInf_le hb (mem_range_self x))
  have heq := ofReal_integral_eq_lintegral_ofReal hsub hnon
  have hz : 0 ≤ ∫ x in K, g x - c := integral_nonneg_of_ae hnon
  have hl : ((∫⁻ x in K, ENNReal.ofReal (g x - c)) : EReal) = ((∫ x in K, g x - c : ℝ) : EReal) := by
    rw [← heq, ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hz]
  change (Model.perimeter K : EReal) + ((∫⁻ x in K, ENNReal.ofReal (g x - c)) : EReal) +
    ((c * (volume K).toReal : ℝ) : EReal) = _
  rw [hl, integral_sub hi hc, setIntegral_const, smul_eq_mul, Measure.real,
    ← EReal.coe_ennreal_toReal hf.2.ne, ← EReal.coe_add, ← EReal.coe_add]
  congr 1
  ring

/-- Finite convexity and coercivity give a global lower bound. -/
theorem potential_bddBelow (hg : Model.potential g) : BddBelow (Set.range g) := by
  have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨R,hR⟩ := hg.2 0
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Model.X n) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨min 0 (-B), ?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases hx : R ≤ ‖x‖
  · exact (min_le_left _ _).trans (hR x hx)
  · have h := hB x (by rw [Metric.mem_closedBall, dist_zero_right]; exact (not_le.mp hx).le)
    rw [Real.norm_eq_abs] at h
    exact (min_le_right _ _).trans (abs_le.mp h).1

/-- A bounded Borel competitor of finite perimeter has finite real energy
for every potential of the model. -/
theorem energy_eq_real_bounded (hf : Model.finitePerimeter K) (hk : Bornology.IsBounded K)
    (hg : Model.potential g) :
    Model.energy g K = (((Model.perimeter K).toReal + ∫ x in K, g x : ℝ) : EReal) := by
  have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  exact energy_eq_real hf hk.measure_lt_top.ne (potential_bddBelow hg)
    ((hcont.continuousOn.integrableOn_compact hk.isCompact_closure).mono_set subset_closure)

/-- On a finite-volume competitor with finite perimeter, finite energy
recovers the actual integrability needed to use the real-valued formula.
There is no boundedness hypothesis on the competitor. -/
theorem energy_lt_top_iff_integrableOn (hf : Model.finitePerimeter K)
    (hv : volume K ≠ ⊤) (hg : Model.potential g) :
    Model.energy g K < ⊤ ↔ IntegrableOn g K := by
  have hb := potential_bddBelow hg
  constructor
  · intro he
    let c := sInf (Set.range g)
    have hc : IntegrableOn (fun _ => c) K := integrableOn_const hv
    have hl : (∫⁻ x in K, ENNReal.ofReal (g x - c)) < ⊤ := by
      by_contra! ht
      have htop := top_unique ht
      change (Model.perimeter K : EReal) + ((∫⁻ x in K, ENNReal.ofReal (g x - c)) : EReal) +
        ((c * (volume K).toReal : ℝ) : EReal) < ⊤ at he
      rw [htop, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hf.2.ne,
        EReal.coe_add_top, EReal.top_add_coe] at he
      exact lt_irrefl _ he
    have hn : ∀ᵐ x ∂volume.restrict K, 0 ≤ g x - c :=
      Eventually.of_forall fun x => sub_nonneg.mpr (csInf_le hb (mem_range_self x))
    have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
    have hi : IntegrableOn (fun x => g x - c) K :=
      ⟨(hcont.sub continuous_const).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr hl⟩
    have heq : (fun x => g x - c + c) = g := funext fun x => sub_add_cancel (g x) c
    rw [← heq]
    exact hi.add hc
  · intro hi
    rw [energy_eq_real hf hv hb hi]
    exact EReal.coe_lt_top _

end Crossing.Contact
end
