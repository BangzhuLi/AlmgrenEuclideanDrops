module

public import Frontier.ShearEnergy
public import Frontier.ShearMoment
public import Frontier.GapIdentity

@[expose] public section

/-! Sharpness of the power two for each fixed Euclidean minimizer.
The competitors are compact convex bodies. Even the uncorrected energy
excess is strictly smaller than any prescribed lower-power penalty. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

/-- Uniformity in the competitor fails for every smaller positive exponent,
even if the Bregman term is discarded. -/
theorem lower_power_counterexample (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g V K)
    {p c : ℝ} (hp : 0 < p) (hp2 : p < 2) (hc : 0 < c) :
    ∃ E, Model.body E ∧ Model.adm V E ∧ 0 < Model.asymmetry K E ∧
      Model.energy g E < Model.energy g K + ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) := by
  obtain ⟨u,v,hu,hv,h⟩ := shear_directions hn
  obtain ⟨d,hd,hl⟩ := shear_asymmetry_lower hk u v hu hv h
  obtain ⟨C,_,hC⟩ := shear_energy_upper hg hk hm hu hv h
  obtain ⟨t,⟨⟨h₁,h₂⟩,ht⟩,ht'⟩ := (((hC.and (power_two_obstruction hp2 hc hd C)).and
    self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))).exists
  change 0 < t at ht
  change t < 1 at ht'
  have hx := hl t ((abs_of_pos ht).trans_le ht'.le) (shearEquiv h t)
    (shear_preserving hu h t) (shear_apply h t)
  rw [abs_of_pos ht] at hx
  refine ⟨_,shear_body hk h t,shear_admissible hk hm.1 hu h t,
    lt_of_lt_of_le (mul_pos hd ht) hx,lt_of_le_of_lt h₁ ?_⟩
  rw [energy_eq_real_bounded hm.1.2.1 hk.1.isBounded hg,← EReal.coe_add,← EReal.coe_add,
    EReal.coe_lt_coe_iff,add_lt_add_iff_left]
  exact lt_of_lt_of_le h₂ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_pos hd ht).le hx hp.le) hc.le)

/-- For each fixed datum the exponent two cannot be reduced.
The same body witnesses the energy and correlation-gap obstructions. -/
theorem sharp_asymmetry_exponent (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g V K)
    {p c : ℝ} (hp : 0 < p) (hp2 : p < 2) (hc : 0 < c) :
    ∃ E, Model.body E ∧ Model.adm V E ∧ IntegrableOn id E volume ∧
      Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
      Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
      Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨E,hE,ha,hd,ht⟩ := lower_power_counterexample hn hg hk hm hp hp2 hc
  have hf : Model.energy g E < ⊤ := by
    rw [energy_eq_real_bounded ha.2.1 hE.1.isBounded hg]
    exact EReal.coe_lt_top _
  have hb : Model.energy g K ≤ Model.energy g K + (Model.bregman g K E : EReal) :=
    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  refine ⟨E,hE,ha,continuous_id.continuousOn.integrableOn_compact hE.1,hf,hd,
    ht.trans_le (add_le_add hb le_rfl),?_⟩
  by_contra! he
  have hu := (add_le_add hb (EReal.coe_le_coe_iff.mpr he)).trans_eq
    (energy_gap_identity hg hk.1 hm.1.2.1 ha.2.1 (ha.2.2.trans hm.1.2.2.symm) hf)
  exact ht.not_ge hu

end Crossing.Contact
end
