import Frontier.CommonScore

/-! Combine the common translation and its compensating product.
The offset, however large, cancels on this whole block. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K A B C : Set (Model.X n)} {p : Model.X n → Model.X n}
  {t : Model.X n} {L R : ℝ}

theorem overlap_block_lower (hk : IsCompact K) (hp : Continuous p)
    (hb : ∀ u, (∫ x in K, inner ℝ (p x) u) = 0)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hbk : B ⊆ K) (hc : C ⊆ (fun x => x+t) '' K)
    (hAB : volume.restrict A + volume.restrict B = volume.restrict K)
    (hl : ∀ x ∈ K, ‖p x‖ ≤ L) (hr : ∀ x ∈ K, ‖x‖ ≤ R) :
    let γ := (volume.restrict A).map (fun x => (x,x+t))
    let π := volume C • γ + (volume.restrict B).prod (volume.restrict C)
    Integrable (fun z => inner ℝ (p z.1) z.2) π →
    volume.real C * ((∫ x in K, inner ℝ (p x) x) - 2*(L*R)*volume.real B) ≤
      ∫ z, inner ℝ (p z.1) z.2 ∂π := by
  intro γ π hi
  have hfin : volume C ≠ ⊤ := (measure_mono hc |>.trans_lt
    (hk.image (continuous_id.add continuous_const)).measure_lt_top).ne
  let _ : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hfin
  have hw : Measurable (fun x : Model.X n => (x,x+t)) :=
    measurable_id.prodMk (measurable_id.add measurable_const)
  have hx : π.map Prod.fst = volume C • volume.restrict K := by
    unfold π γ
    rw [Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hw,Measure.map_fst_prod,restrict_apply_univ]
    change volume C • (volume.restrict A).map id + _ = _
    rw [Measure.map_id,← smul_add,hAB]
  rw [balanced_block_offset hk hp hb hfin hx hi t]
  let F := fun z : Model.X n × Model.X n => inner ℝ (p z.1) (z.2 - t)
  have hF : Continuous F := (hp.comp continuous_fst).inner (continuous_snd.sub continuous_const)
  let f := fun x => inner ℝ (p x) x
  have hI : Integrable f (volume.restrict A + volume.restrict B) := by
    rw [hAB]
    exact (hp.inner continuous_id).continuousOn.integrableOn_compact hk
  obtain ⟨ha,hb'⟩ := integrable_add_measure.mp hI
  have hcomp : F ∘ (fun x => (x,x+t)) = f := by
    funext x
    simp only [Function.comp_apply,F,f,add_sub_cancel_right]
  have hg : Integrable F γ :=
    (integrable_map_measure hF.aestronglyMeasurable hw.aemeasurable).mpr (hcomp.symm ▸ ha)
  have hga : (∫ z, F z ∂γ) = ∫ x in A, f x := by
    unfold γ
    rw [integral_map hw.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (congrFun hcomp))
  obtain ⟨hi',hle⟩ := product_score_lower hk hp hB hC hbk hc hl hr
  have hK : (∫ x in K, f x) = (∫ x in A, f x) + (∫ x in B, f x) := by
    rw [← hAB,integral_add_measure ha hb']
  have hd : (∫ x in B, f x) ≤ L*R*volume.real B :=
    (abs_le.mp (restrict_score_estimate
      (ne_top_of_le_ne_top hk.measure_ne_top (measure_mono hbk))
      (fun x hx => hl x (hbk hx)) (fun x hx => hr x (hbk hx)))).2
  change volume.real C * ((∫ x in K, f x) - _) ≤ ∫ z, F z ∂π
  unfold π
  rw [hK,integral_add_measure (hg.smul_measure hfin) hi',
    integral_smul_measure,hga,smul_eq_mul,← measureReal_def]
  linarith only [hle,mul_le_mul_of_nonneg_left hd (measureReal_nonneg (μ := volume) (s := C))]

end Crossing.Contact
end
