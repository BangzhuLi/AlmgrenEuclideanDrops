import Frontier.ScoreScale

/-! Subtract the aligning translation in a block whose first marginal
is a constant multiple of the balanced source. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p : Model.X n → Model.X n}
  {π : Measure (Model.X n × Model.X n)} {s : ℝ≥0∞}

theorem balanced_block_offset (hk : IsCompact K) (hp : Continuous p)
    (hb : ∀ u, (∫ x in K, inner ℝ (p x) u) = 0)
    (ht : s ≠ ⊤) (h : π.map Prod.fst = s • volume.restrict K)
    (hi : Integrable (fun z => inner ℝ (p z.1) z.2) π) (t : Model.X n) :
    (∫ z, inner ℝ (p z.1) z.2 ∂π) =
      ∫ z, inner ℝ (p z.1) (z.2 - t) ∂π := by
  have hc : Continuous (fun x => inner ℝ (p x) t) := hp.inner continuous_const
  have hJ : Integrable (fun x => inner ℝ (p x) t) (π.map Prod.fst) := by
    rw [h]
    exact (hc.continuousOn.integrableOn_compact hk).smul_measure ht
  have hI : Integrable (fun z => inner ℝ (p z.1) t) π :=
    (integrable_map_measure hJ.1 measurable_fst.aemeasurable).mp hJ
  have heq := integral_map measurable_fst.aemeasurable hJ.1
  rw [h,integral_smul_measure,hb,smul_zero] at heq
  simp_rw [inner_sub_right]
  rw [integral_sub hi hI,← heq,sub_zero]

theorem restrict_score_estimate {B : Set (Model.X n)} {L R : ℝ}
    (hμ : volume B ≠ ⊤)
    (hl : ∀ x ∈ B, ‖p x‖ ≤ L) (hr : ∀ x ∈ B, ‖x‖ ≤ R) :
    |∫ x in B, inner ℝ (p x) x| ≤ L*R*volume.real B := by
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hμ)
  intro x hx
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul (hl x hx) (hr x hx) (norm_nonneg _) ((norm_nonneg _).trans (hl x hx)))

end Crossing.Contact
end
