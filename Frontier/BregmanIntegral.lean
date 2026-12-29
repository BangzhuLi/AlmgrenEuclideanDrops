module

public import Frontier.BregmanAE
public import Frontier.EnergyBridge

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

theorem lift_marginal_integral {p : Model.X n × Model.X n → Model.X n}
    (hp : Measurable p) (he : π.map p = volume.restrict K) (hi : IntegrableOn g K) :
    Integrable (fun z => g (p z)) π ∧ (∫ z, g (p z) ∂π) = ∫ x in K, g x := by
  have h : Integrable g (π.map p) := he.symm ▸ (show Integrable g (volume.restrict K) from hi)
  exact ⟨(integrable_map_measure h.1 hp.aemeasurable).mp h,
    (integral_map hp.aemeasurable h.1).symm.trans (by rw [he])⟩

/-- Use both exact marginals. All costs are real and integrable in this identity. -/
theorem integral_bregmanCost (hπ : Model.coupling K E π)
    (hk : IntegrableOn g K) (he : IntegrableOn g E) (hl : Integrable (Model.linearCost g) π) :
    Integrable (bregmanCost g) π ∧
    (∫ z, bregmanCost g z ∂π) =
      (∫ y in E, g y) - (∫ x in K, g x) - ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨hi,hx⟩ := lift_marginal_integral measurable_fst hπ.2.1 hk
  obtain ⟨hj,hy⟩ := lift_marginal_integral measurable_snd hπ.2.2 he
  refine ⟨(hj.sub hi).sub hl, ?_⟩
  unfold bregmanCost
  have hji : Integrable (fun z => g z.2 - g z.1) π := hj.sub hi
  rw [integral_sub hji hl, integral_sub hj hi, hy, hx]

/-- The infimum over all couplings is bounded by the actual plan's integral. -/
theorem bregman_le_plan (hg : ConvexOn ℝ univ g) (hπ : Model.coupling K E π)
    (hi : Integrable (bregmanCost g) π) :
    (Model.bregman g K E : EReal) ≤ ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) := by
  have hn := coupling_bregman_nonneg hg hπ
  have h : Model.bregman g K E ≤ ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π := iInf₂_le π hπ
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  have h' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rwa [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at h'

/-- Algebraic passage from the linear inequality to the exact plan bound
and its strict-convexity equality implication, without boundedness of E. -/
theorem real_energy_of_linear_comparison
    (hg : ConvexOn ℝ univ g) (hk : Model.finitePerimeter K) (he : Model.finitePerimeter E)
    (hπ : Model.coupling K E π) (hi : IntegrableOn g K) (hj : IntegrableOn g E)
    (hl : Integrable (Model.linearCost g) π)
    (hcmp : 0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
      ∫ z, Model.linearCost g z ∂π) :
    Integrable (bregmanCost g) π ∧
    (Model.perimeter K).toReal + (∫ x in K, g x) + (∫ z, bregmanCost g z ∂π) ≤
      (Model.perimeter E).toReal + (∫ y in E, g y) ∧
    (StrictConvexOn ℝ univ g → (Model.perimeter E).toReal + (∫ y in E, g y) ≤
      (Model.perimeter K).toReal + (∫ x in K, g x) → E =ᵐ[volume] K) := by
  obtain ⟨hb,ht⟩ := integral_bregmanCost hπ hi hj hl
  refine ⟨hb, by linarith only [ht,hcmp], ?_⟩
  intro hs hh
  apply sets_ae_eq_of_bregman_zero hs hk.1 he.1 hπ hb
  exact le_antisymm (by linarith only [ht,hcmp,hh])
    (integral_nonneg_of_ae (coupling_bregman_nonneg hg hπ))

end Crossing.Contact
end
