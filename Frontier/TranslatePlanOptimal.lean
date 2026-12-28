import Frontier.TranslatePlanCost

/-! Bregman optimal plans to a translated target and a canonical optimizer. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {a : Model.X n}
  {g : Model.X n → ℝ} {π ρ : Measure (Model.X n × Model.X n)}


theorem translated_bregman_value (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) :
    let d := (∫ y in (fun x => x+a) '' K, g y) - (∫ x in K, g x)
    0 ≤ d ∧ Model.bregman g K E = ENNReal.ofReal d := by
  intro d
  let μ := (bodyDiagonal K).map (planOffset a)
  have hμ : Model.coupling K E μ :=
    translate_plan_forward hm.1.1.measurableSet ha (bodyDiagonal_coupling hm.1.1)
  obtain ⟨hi,hj,h⟩ := translated_bregman_real hn hv hg hm ha hμ
  have h₀ := (translatedRemainder_zero_iff hg.1 hm.1.1.measurableSet ha hμ hj).mpr
    ((translated_fibres_iff a g (bodyDiagonal K)).mpr (bodyDiagonal_fibres K g))
  rw [h₀,add_zero] at h
  have hnon := coupling_bregman_nonneg hg.1 hμ
  refine ⟨(integral_nonneg_of_ae hnon).trans_eq h,le_antisymm ?_ ?_⟩
  · unfold Model.bregman
    apply iInf_le_of_le μ
    apply iInf_le_of_le hμ
    change (∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon,h]
  refine le_iInf fun π => le_iInf fun hπ => ?_
  obtain ⟨hi',_,h'⟩ := translated_bregman_real hn hv hg hm ha hπ
  change _ ≤ ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (coupling_bregman_nonneg hg.1 hπ),h']
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (integral_nonneg_of_ae (translatedRemainder_nonneg hg.1 hm.1.1.measurableSet ha hπ)))

/-- R53, equation E.10. Optimality is equality to the original ENNReal
infimum, for an arbitrary unnormalized coupling. -/
theorem translated_plan_optimal_iff (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K))
    (hπ : Model.coupling K E π) :
    ((∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π) = Model.bregman g K E) ↔
      ∀ᵐ z ∂π, gradient g (z.2-a) = gradient g z.1 := by
  obtain ⟨hd,hd'⟩ := translated_bregman_value hn hv hg hm ha
  obtain ⟨hi,hj,h⟩ := translated_bregman_real hn hv hg hm ha hπ
  have hnon := coupling_bregman_nonneg hg.1 hπ
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon,hd',
      ← translatedRemainder_zero_iff hg.1 hm.1.1.measurableSet ha hπ hj]
  constructor
  · intro hlim
    have hh := congrArg ENNReal.toReal hlim
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon), ENNReal.toReal_ofReal hd] at hh
    linarith only [h,hh]
  intro h₀
  rw [h,h₀,add_zero]

theorem translated_diagonal_optimal (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) :
    let π := (bodyDiagonal K).map (planOffset a)
    Model.coupling K E π ∧
      (∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π) = Model.bregman g K E := by
  intro π
  have hπ : Model.coupling K E π :=
    translate_plan_forward hm.1.1.measurableSet ha (bodyDiagonal_coupling hm.1.1)
  exact ⟨hπ,(translated_plan_optimal_iff hn hv hg hm ha hπ).mpr
    ((translated_fibres_iff a g (bodyDiagonal K)).mpr (bodyDiagonal_fibres K g))⟩

end Crossing.Contact
end
