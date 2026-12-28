import Frontier.PerimeterTranslation
import Frontier.Hessian

/-! Shifting the second marginal gives a bijection between self-couplings
and plans to an arbitrary representative of the translated target. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {a : Model.X n}
  {g : Model.X n → ℝ} {π ρ : Measure (Model.X n × Model.X n)}


def planOffset (a : Model.X n) (z : Model.X n × Model.X n) := (z.1,z.2+a)

theorem planOffset_measurable (a : Model.X n) : Measurable (planOffset a) :=
  measurable_fst.prodMk (measurable_snd.add_const a)

theorem planOffset_inverse (a : Model.X n) (π : Measure (Model.X n × Model.X n)) :
    (π.map (planOffset a)).map (planOffset (-a)) = π := by
  rw [Measure.map_map (planOffset_measurable _) (planOffset_measurable _)]
  have h : planOffset (-a) ∘ planOffset a = id := by
    funext z
    simp [planOffset]
  rw [h,Measure.map_id]

theorem translated_marginal (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) :
    (volume.restrict K).map (fun x => x+a) = volume.restrict E := by
  rw [volume_restrict_translation hk, Measure.restrict_congr_set ha]

theorem translate_plan_forward (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hρ : Model.coupling K K ρ) :
    Model.coupling K E (ρ.map (planOffset a)) := by
  let _ := hρ.1
  refine ⟨inferInstance,?_,?_⟩
  · rw [Measure.map_map measurable_fst (planOffset_measurable _)]
    exact hρ.2.1
  rw [Measure.map_map measurable_snd (planOffset_measurable _)]
  change ρ.map ((fun y => y + a) ∘ Prod.snd) = _
  have hadd : Measurable (fun y => y + a) := measurable_id.add_const a
  rw [← Measure.map_map hadd measurable_snd, hρ.2.2,
    translated_marginal hk ha]

theorem translated_marginal_back (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π) :
    π.map (fun z => z.2 - a) = volume.restrict K := by
  change π.map ((fun y => y - a) ∘ Prod.snd) = _
  have hsub : Measurable (fun y => y - a) := measurable_id.sub_const a
  have hadd : Measurable (fun y => y + a) := measurable_id.add_const a
  rw [← Measure.map_map hsub measurable_snd, hπ.2.2, ← translated_marginal hk ha,
    Measure.map_map hsub hadd]
  simp [Function.comp_def]

theorem translate_plan_back (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π) :
    Model.coupling K K (π.map (planOffset (-a))) := by
  let _ := hπ.1
  refine ⟨inferInstance,?_,?_⟩
  · rw [Measure.map_map measurable_fst (planOffset_measurable _)]
    exact hπ.2.1
  rw [Measure.map_map measurable_snd (planOffset_measurable _)]
  simpa only [Function.comp_def,planOffset,sub_eq_add_neg] using translated_marginal_back hk ha hπ

theorem self_coupling_of_maps (hk : IsCompact K)
    (h₁ : ρ.map Prod.fst = volume.restrict K) (h₂ : ρ.map Prod.snd = volume.restrict K) :
    Model.coupling K K ρ := by
  have hmass : ρ univ = volume K := by
    rw [← Measure.restrict_apply_univ (μ := volume) K,← h₁,
      Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  exact ⟨⟨hmass.trans_lt hk.measure_lt_top⟩,h₁,h₂⟩

def bodyDiagonal (K : Set (Model.X n)) := (volume.restrict K).map (fun x => (x,x))

theorem bodyDiagonal_coupling (hk : IsCompact K) : Model.coupling K K (bodyDiagonal K) := by
  have h : Measurable (fun x : Model.X n => (x,x)) := measurable_id.prodMk measurable_id
  apply self_coupling_of_maps hk
  · rw [bodyDiagonal,Measure.map_map measurable_fst h]
    exact Measure.map_id
  rw [bodyDiagonal,Measure.map_map measurable_snd h]
  exact Measure.map_id

theorem bodyDiagonal_fibres (K : Set (Model.X n)) (g : Model.X n → ℝ) :
    ∀ᵐ z ∂bodyDiagonal K, gradient g z.1 = gradient g z.2 := by
  have h : Measurable (fun x : Model.X n => (x,x)) := measurable_id.prodMk measurable_id
  have hg := Crossing.Alex.gradient_measurable g
  apply (ae_map_iff h.aemeasurable
    (measurableSet_eq_fun (hg.comp measurable_fst) (hg.comp measurable_snd))).mpr
  exact Eventually.of_forall fun _ => rfl

theorem translated_fibres_iff (a : Model.X n) (g : Model.X n → ℝ)
    (ρ : Measure (Model.X n × Model.X n)) :
    (∀ᵐ z ∂ρ.map (planOffset a), gradient g (z.2-a) = gradient g z.1) ↔
    (∀ᵐ z ∂ρ, gradient g z.1 = gradient g z.2) := by
  have hg := Crossing.Alex.gradient_measurable g
  have hb : MeasurableSet {z : Model.X n × Model.X n | gradient g (z.2-a) = gradient g z.1} :=
    measurableSet_eq_fun (hg.comp (measurable_snd.sub_const a)) (hg.comp measurable_fst)
  rw [ae_map_iff (planOffset_measurable a).aemeasurable hb]
  simp only [planOffset,add_sub_cancel_right,eq_comm]

end Crossing.Contact
end
