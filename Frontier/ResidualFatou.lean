import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Superpose a trace liminf with Fatou for the nonnegative residual.
Writing the bound additively avoids subtraction of infinite masses. -/
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact

/-- A common tail controls both independent nonnegative sequences. -/
theorem nonnegative_liminf_add (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (a+b) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  apply ENNReal.iSup_add_iSup_le
  intro i j
  refine le_iSup_of_le (max i j) ?_
  refine le_iInf fun k => le_iInf fun hk => ?_
  exact add_le_add (iInf_le_of_le k (iInf_le _ ((le_max_left i j).trans hk)))
    (iInf_le_of_le k (iInf_le _ ((le_max_right i j).trans hk)))

theorem residual_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F B : ℕ → X → ℝ} {f b : X → ℝ} {c : ℝ} {q : ℝ≥0∞}
    (hc : 0 ≤ c)
    (hF : ∀ i, Measurable (F i)) (hB : ∀ i, Measurable (B i)) (hb : Measurable b)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => B i x) atTop (𝓝 (b x)))
    (hpos : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, 0 ≤ B i x ∧ c * B i x ≤ F i x)
    (hbonus : q + (∫⁻ x, ENNReal.ofReal (b x) ∂μ) ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (B i x) ∂μ) atTop) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ENNReal.ofReal c * q ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (F i x) ∂μ) atTop := by
  let C := ENNReal.ofReal c
  let R := fun i x => ENNReal.ofReal (F i x - c * B i x)
  let A := fun i => ∫⁻ x, R i x ∂μ
  let T := fun i => ∫⁻ x, ENNReal.ofReal (B i x) ∂μ
  have hR (i) : Measurable (R i) := ((hF i).sub ((hB i).const_mul c)).ennreal_ofReal
  have hh : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      liminf A atTop + C * (∫⁻ x, ENNReal.ofReal (b x) ∂μ) := by
    refine le_trans ?_ (add_le_add (lintegral_liminf_le (μ := μ) (u := atTop) hR) le_rfl)
    rw [← lintegral_const_mul C hb.ennreal_ofReal,
      ← lintegral_add_right _ (show Measurable (fun x => C * ENNReal.ofReal (b x)) from hb.ennreal_ofReal.const_mul C)]
    apply lintegral_mono_ae
    filter_upwards [hf,ht] with x hx htx
    have hr : liminf (fun i => R i x) atTop = ENNReal.ofReal (f x - c * b x) :=
      (ENNReal.tendsto_ofReal (hx.sub (htx.const_mul c))).liminf_eq
    rw [hr,show C = ENNReal.ofReal c from rfl,← ENNReal.ofReal_mul hc]
    exact (le_of_eq (congrArg ENNReal.ofReal (sub_add_cancel (f x) (c * b x)).symm)).trans
      ENNReal.ofReal_add_le
  have hmul : C * liminf T atTop ≤ liminf ((fun _ : ℕ => C) * T) atTop := by
    simpa only [liminf_const] using (ENNReal.le_liminf_mul
      (u := fun _ : ℕ => C) (v := T) (f := atTop))
  refine (add_le_add hh (le_refl (C*q))).trans ?_
  rw [add_assoc,add_comm (C * _),← mul_add]
  refine (add_le_add (le_refl (liminf A atTop))
    ((mul_le_mul_of_nonneg_left hbonus (bot_le : (0:ℝ≥0∞) ≤ C)).trans hmul)).trans ?_
  refine (nonnegative_liminf_add A ((fun _ : ℕ => C) * T)).trans (le_of_eq (liminf_congr ?_))
  filter_upwards [hpos] with i hi
  change A i + C * T i = _
  unfold A T
  rw [← lintegral_const_mul C (hB i).ennreal_ofReal,← lintegral_add_left (hR i)]
  apply lintegral_congr_ae
  filter_upwards [hi] with x hx
  change ENNReal.ofReal (F i x - c * B i x) + ENNReal.ofReal c * ENNReal.ofReal (B i x) = _
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add (sub_nonneg.mpr hx.2)
    (mul_nonneg hc hx.1),sub_add_cancel]

end Crossing.Contact
end
