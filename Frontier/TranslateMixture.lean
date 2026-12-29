module

public import Frontier.ModulusCenter
public import Frontier.FlatTranslations

@[expose] public section

/-! A subprobability mixture of translates that is characteristic on
the whole target and nonzero cannot lose mass or split. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K F : Set (Model.X n)} {u v : Model.X n} {μ : Measure (Model.X n)}

theorem translation_determined_ae (hk : IsCompact K) (hpos : 0 < volume.real K)
    (h : ((fun x => x+u) '' K) =ᵐ[volume] ((fun x => x+v) '' K)) :
    u = v := by
  have hid : IntegrableOn (fun z => z) K volume := continuous_id.continuousOn.integrableOn_compact hk
  have law (a : Model.X n) :
      (∫ z in (fun x => x+a) '' K, z) = (∫ z in K, z) + volume.real K • a := by
    have he : MeasurableEmbedding (fun z => z+a) :=
      (MeasurableEquiv.addRight a).measurableEmbedding
    rw [(measurePreserving_add_right volume a).setIntegral_image_emb he]
    change (∫ z in K, z+a) = _
    rw [integral_add hid (integrableOn_const hk.measure_ne_top),setIntegral_const]
  have heq := setIntegral_congr_set (f := fun z => z) h
  rw [law u,law v] at heq
  exact smul_right_injective _ hpos.ne' (add_left_cancel heq)

theorem translate_mixture_ae (hk : MeasurableSet K) (hf : MeasurableSet F)
    (hp : 0 < volume F) (hm : μ univ ≤ 1)
    (h : ∀ᵐ y ∂volume, μ {u | y-u ∈ K} = F.indicator (fun _ => (1:ℝ≥0∞)) y) :
    μ univ = 1 ∧ ∀ᵐ u ∂μ, F =ᵐ[volume] ((fun x => x+u) '' K) := by
  have h₁ : μ univ = 1 := by
    have : NeZero (volume.restrict F) := ⟨fun he => by
      have hz := congrArg (fun ρ : Measure (Model.X n) => ρ univ) he
      simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at hz
      exact hp.ne' hz⟩
    obtain ⟨y,hy,hs⟩ := ((ae_restrict_mem hf).and (ae_restrict_of_ae h)).exists
    rw [indicator_of_mem hy] at hs
    exact le_antisymm hm (hs.symm.trans_le (measure_mono (subset_univ _)))
  have : IsFiniteMeasure μ := ⟨h₁.trans_lt ENNReal.one_lt_top⟩
  have h₂ : ∀ᵐ y ∂volume, ∀ᵐ u ∂μ, y ∈ F ↔ y-u ∈ K := by
    filter_upwards [h] with y hy
    by_cases hF : y ∈ F
    · rw [indicator_of_mem hF] at hy
      have ha : MeasurableSet {u | y-u ∈ K} := (measurable_const.sub measurable_id) hk
      have hb : ∀ᵐ u ∂μ, y-u ∈ K := by
        rw [ae_iff]
        change μ {u | y-u ∈ K}ᶜ = 0
        rw [measure_compl ha (measure_ne_top _ _),h₁,hy,tsub_self]
      exact hb.mono (fun _ hu => iff_of_true hF hu)
    · rw [indicator_of_notMem hF] at hy
      have hb : ∀ᵐ u ∂μ, y-u ∉ K := by simpa only [ae_iff,not_not] using hy
      exact hb.mono (fun _ hu => iff_of_false hF hu)
  have hmeas : MeasurableSet {z : Model.X n × Model.X n | z.1 ∈ F ↔ z.1-z.2 ∈ K} := by
    have hA : MeasurableSet {z : Model.X n × Model.X n | z.1 ∈ F} := measurable_fst hf
    have hB : MeasurableSet {z : Model.X n × Model.X n | z.1-z.2 ∈ K} :=
      (measurable_fst.sub measurable_snd) hk
    convert (hA.inter hB).union (hA.compl.inter hB.compl) using 1
    ext z
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  refine ⟨h₁,?_⟩
  filter_upwards [(ae_ae_comm (p := fun y u => y ∈ F ↔ y-u ∈ K) hmeas).mp h₂] with u hu
  filter_upwards [hu] with y hy
  apply propext
  rw [hy]
  exact ⟨fun hK => ⟨y-u,hK,sub_add_cancel y u⟩, by rintro ⟨x,hx,rfl⟩; simpa⟩

theorem translate_mixture_dirac (hk : IsCompact K) (hpos : 0 < volume.real K)
    (hf : MeasurableSet F) (hp : 0 < volume F) (hm : μ univ ≤ 1)
    (h : ∀ᵐ y ∂volume, μ {u | y-u ∈ K} = F.indicator (fun _ => (1:ℝ≥0∞)) y) :
    ∃ u, μ = Measure.dirac u ∧ F =ᵐ[volume] ((fun x => x+u) '' K) := by
  obtain ⟨h₁,h₂⟩ := translate_mixture_ae hk.measurableSet hf hp hm h
  have : NeZero μ := ⟨fun h0 => by simp [h0] at h₁⟩
  obtain ⟨u,hu⟩ := h₂.exists
  have hfix : ∀ᵐ v ∂μ, v = u :=
    h₂.mono (fun _ hv => translation_determined_ae hk hpos (hv.symm.trans hu))
  refine ⟨u,?_,hu⟩
  ext A hA
  rw [Measure.dirac_apply' _ hA]
  by_cases ha : u ∈ A
  · rw [indicator_of_mem ha]
    change μ A = 1
    rw [← h₁]
    exact measure_congr (hfix.mono fun v hv => by simp [hv,ha])
  · rw [indicator_of_notMem ha]
    exact (measure_congr (t := ∅) (μ := μ) (s := A)
      (hfix.mono fun v hv => by simp [hv,ha])).trans measure_empty

end Crossing.Contact
end
