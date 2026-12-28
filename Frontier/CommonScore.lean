import Frontier.ScoreOffset

/-! The common translation block loses only order of the missing mass. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K A B C : Set (Model.X n)} {p : Model.X n → Model.X n}
  {t : Model.X n} {L R : ℝ}

theorem product_score_lower (hk : IsCompact K) (hp : Continuous p) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hb : B ⊆ K) (hc : C ⊆ (fun x => x+t) '' K)
    (hl : ∀ x ∈ K, ‖p x‖ ≤ L) (hr : ∀ x ∈ K, ‖x‖ ≤ R) :
    let F := fun z : Model.X n × Model.X n => inner ℝ (p z.1) (z.2 - t)
    let μ := (volume.restrict B).prod (volume.restrict C)
    Integrable F μ ∧ -(L*R*(volume.real B * volume.real C)) ≤ ∫ z, F z ∂μ := by
  intro F μ
  have h₁ : volume B < ⊤ := measure_mono hb |>.trans_lt hk.measure_lt_top
  have h₂ : volume C < ⊤ := measure_mono hc |>.trans_lt (hk.image (continuous_id.add continuous_const)).measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr h₁.ne
  let _ : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr h₂.ne
  have hF : Continuous F := (hp.comp continuous_fst).inner (continuous_snd.sub continuous_const)
  have hμ : μ.real univ = volume.real B * volume.real C := by
    unfold μ
    rw [measureReal_def,← univ_prod_univ,Measure.prod_prod,restrict_apply_univ,
      restrict_apply_univ,ENNReal.toReal_mul]
    rfl
  have hbd : ∀ᵐ z ∂μ, ‖F z‖ ≤ L*R := by
    have hm : ∀ᵐ z ∂μ, z ∈ B ×ˢ C := by
      have hX : ∀ᵐ z ∂μ.map Prod.fst, z ∈ B := by
        unfold μ
        rw [Measure.map_fst_prod]
        exact ae_smul_measure (ae_restrict_mem hB) _
      have hY : ∀ᵐ z ∂μ.map Prod.snd, z ∈ C := by
        unfold μ
        rw [Measure.map_snd_prod]
        exact ae_smul_measure (ae_restrict_mem hC) _
      exact (ae_of_ae_map measurable_fst.aemeasurable hX).and
        (ae_of_ae_map measurable_snd.aemeasurable hY)
    filter_upwards [hm] with z hz
    have hx := hl _ (hb hz.1)
    have hy : ‖z.2 - t‖ ≤ R := by
      obtain ⟨y,hY,hy⟩ := hc hz.2
      rw [← hy,add_sub_cancel_right]
      exact hr _ hY
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable _ hbd
  refine ⟨hi,?_⟩
  have ht := integral_mono_ae (integrable_const (μ := μ) (-(L*R))) hi
    (hbd.mono fun z hz => (abs_le.mp (Real.norm_eq_abs _ ▸ hz)).1)
  simpa only [integral_const,hμ,smul_eq_mul,mul_neg,neg_mul,mul_comm] using ht

end Crossing.Contact
end
