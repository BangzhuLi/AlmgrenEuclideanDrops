import Frontier.ExchangeFill

/-! Correlation on an unnormalized measure. Only divide by its common
scale, never by an exceptional mass. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {p : Model.X n → Model.X n} {π : Measure (Model.X n × Model.X n)} {s : ℝ≥0∞}

theorem scaled_correlation (hk : IsCompact K) (hg : ConvexOn ℝ univ g)
    (he : MeasurableSet E) (hi : IntegrableOn id E)
    (hs : s ≠ 0) (ht : s ≠ ⊤)
    (h₁ : π.map Prod.fst = s • volume.restrict K)
    (h₂ : π.map Prod.snd = s • volume.restrict E) :
    Integrable (fun z => inner ℝ (gradient g z.1) z.2) π ∧
    (∫ z, inner ℝ (gradient g z.1) z.2 ∂π) ≤ s.toReal * Model.correlation g K E := by
  let ρ := s⁻¹ • π
  have hx : ρ.map Prod.fst = volume.restrict K := by
    unfold ρ
    rw [Measure.map_smul _ measurable_fst.aemeasurable,h₁,smul_smul,
      ENNReal.inv_mul_cancel hs ht,one_smul]
  have hy : ρ.map Prod.snd = volume.restrict E := by
    unfold ρ
    rw [Measure.map_smul _ measurable_snd.aemeasurable,h₂,smul_smul,
      ENNReal.inv_mul_cancel hs ht,one_smul]
  have hρ : Model.coupling K E ρ := by
    refine ⟨⟨?_⟩,hx,hy⟩
    rw [← preimage_univ (f := Prod.fst),← Measure.map_apply measurable_fst MeasurableSet.univ,
      hx,Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  obtain ⟨B,hB⟩ := coupling_correlation_bound hg hk he hi
  have hh : (∫ z, inner ℝ (gradient g z.1) z.2 ∂ρ) ≤ Model.correlation g K E := by
    refine le_csSup ⟨B,?_⟩ ⟨ρ,hρ,rfl⟩
    rintro _ ⟨τ,hτ,rfl⟩
    exact (le_abs_self _).trans (hB τ hτ).2
  have heq : π = s • ρ := by
    unfold ρ
    rw [smul_smul,ENNReal.mul_inv_cancel hs ht,one_smul]
  rw [heq,integral_smul_measure,smul_eq_mul]
  exact ⟨(integrable_smul_measure hs ht).mpr (hB ρ hρ).1,
    mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg⟩

end Crossing.Contact
end
