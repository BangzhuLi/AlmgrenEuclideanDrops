module

public import Frontier.StationaryCompletion
public import Frontier.GapRigidity
public import Frontier.TranslationEquality

@[expose] public section

/-! A zero stationary gap forces translation. The calibration is then
realized by the translation itself, before null-set normalization. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_zero_translate (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K) (hi : IntegrableOn id E)
    (hz : Model.gap g K E = 0) : Model.translate K E := by
  obtain ⟨f,hf',_,hfg⟩ := coercive_completion_on_compact hc h.1.1
  have hmin := stationary_convex_min_completion hn hg hc h hf' hfg
  have hv : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (measure_pos_of_nonempty_interior volume h.1.2.2).ne'
      h.1.1.measure_ne_top
  apply (gap_zero_iff_translate hn hv hf' hmin ⟨hv,hf,hm.trans hmin.2.1⟩ hi).mp
  exact (gap_congr_source h.1.1.measurableSet hf.1 hfg).trans hz

theorem stationary_translate_graph (hn : 1 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (ht : Model.translate K E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
        ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  obtain ⟨u,hu⟩ := ht
  let μ := volume.restrict K
  let T := fun x => x + u
  let S := fun x => x - u
  let W := fun x => (x,T x)
  let π := μ.map W
  have hT : Measurable T := measurable_id.add measurable_const
  have hS : Measurable S := measurable_id.sub measurable_const
  have hW : Measurable W := measurable_id.prodMk hT
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr h.1.1.measure_ne_top
  have hπ : Model.coupling K E π := by
    refine ⟨by unfold π; infer_instance,?_,?_⟩
    · exact (Measure.map_map measurable_fst hW).trans Measure.map_id
    · exact (Measure.map_map measurable_snd hW).trans
        ((volume_restrict_translation h.1.1.measurableSet u).trans
          (Measure.restrict_congr_set hu).symm)
  have hint : Integrable (Model.linearCost g) π := by
    have h' : Model.coupling K ((fun x => x + u) '' K) π :=
      ⟨hπ.1,hπ.2.1,hπ.2.2.trans (Measure.restrict_congr_set hu)⟩
    have hs : IsCompact ((fun x => x + u) '' K) := h.1.1.image (continuous_id.add continuous_const)
    exact coupling_linear_integrable h.1.1 hs.isBounded hs.measurableSet hg h'
  refine ⟨π,hπ,hint,?_,T,S,hT,hS,?_⟩
  · rw [perimeter_congr_ae hu,perimeter_translation,sub_self,zero_add]
    refine (stationary_direction_zero hn hg hc h u).symm.trans ?_
    rw [show π = μ.map W from rfl,integral_map hW.aemeasurable hint.aestronglyMeasurable]
    simp only [μ,W,T,Model.linearCost,add_sub_cancel_left]
  · refine (ae_map_iff hW.aemeasurable
      ((measurableSet_eq_fun (hT.comp measurable_fst) measurable_snd).inter
        (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst))).mpr ?_
    exact Eventually.of_forall fun x => ⟨rfl,add_sub_cancel_right x u⟩

end Crossing.Contact
end
