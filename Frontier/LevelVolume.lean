module

public import Frontier.LayerConvergence
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Continuous volume and exact volume selection for convex sublevels. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {f : Model.X n → ℝ} {a b c : ℝ} {p : Model.X n}

/-- A strict low point rules out a plateau of positive Haar measure at a given
height. Every point on the level lies in the frontier of the strict sublevel.
No regularity, boundedness, or nonzero-gradient hypothesis is needed. -/
theorem convex_level_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ} {y : E}
    (hg : ConvexOn ℝ univ g) (hy : g y < c) : μ {x | g x = c} = 0 := by
  have hs : Convex ℝ {x | g x < c} := by simpa using hg.convex_lt c
  refine measure_mono_null ?_ (hs.addHaar_frontier μ)
  intro x hx
  change g x = c at hx
  refine ⟨?_, ?_⟩
  · have hseg : openSegment ℝ y x ⊆ {z | g z < c} := by
      rintro _ ⟨s, t, hs, ht, he, rfl⟩
      calc
        g (s • y + t • x) ≤ s • g y + t • g x :=
          hg.2 (mem_univ y) (mem_univ x) hs.le ht.le he
        _ < s • c + t • c := add_lt_add_of_lt_of_le
          (smul_lt_smul_of_pos_left hy hs) (smul_le_smul_of_nonneg_left hx.le ht.le)
        _ = c := Convex.combo_self he _
    exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ y x))
  · intro hi
    have hi' := interior_subset hi
    change g x < c at hi'
    exact hi'.ne hx

/-- Each of the candidate closed sublevels has nonempty interior, including
the lower endpoint. -/
theorem convex_sublevel_body (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < c) (hb : IsCompact {x | f x ≤ b}) (hcb : c ≤ b) :
    Model.body {x | f x ≤ c} := by
  refine ⟨hb.of_isClosed_subset (isClosed_le hf continuous_const)
    (fun _ hx => le_trans hx hcb), ?_, p, ?_⟩
  · simpa using hc.convex_le c
  · have hs : {x | f x < c} ⊆ {x | f x ≤ c} := fun x hx => (show f x < c from hx).le
    exact interior_maximal hs (isOpen_lt hf continuous_const) hp

/-- Continuity for arbitrary integrable weights. Use the dominated convergence
result for compact graph layers with unit speed and zero quadratic error. -/
theorem continuousOn_convex_sublevel_integral (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < a) (hb : IsCompact {x | f x ≤ b})
    {w : Model.X n → ℝ} (hw : IntegrableOn w {x | f x ≤ b} volume) :
    ContinuousOn (fun t => ∫ x in {x | f x ≤ t}, w x) (Icc a b) := by
  intro c hci
  let D := {x | f x ≤ b}
  let K := {x | f x ≤ c}
  let d := fun x => f x - c
  have hsub : K ⊆ D := fun _ hx => le_trans hx hci.2
  have hm : MeasurableSet K := (isClosed_le hf continuous_const).measurableSet
  have hk : ∀ x, x ∈ K ↔ d x ≤ 0 := by
    intro x
    change f x ≤ c ↔ f x - c ≤ 0
    exact sub_nonpos.symm
  have hz : volume {x | d x = 0} = 0 := by
    simpa only [d, sub_eq_zero] using convex_level_null volume hc (hp.trans_le hci.1)
  have ht := layerRegion_integral_tendsto (ψ := fun _ => 1) hb hsub hm hk
    (hf.sub continuous_const) continuous_const hz 0 hw
  have hs : Tendsto (fun t => t - c) (𝓝[Icc a b] c) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Icc a b) (tendsto_id (x := 𝓝 c) |>.sub_const c))
  refine (ht.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hti
  have he : layerRegion D d (fun _ => 1) 0 (t - c) = {x | f x ≤ t} := by
    simp only [layerRegion, d, mul_one, zero_mul, add_zero, sub_le_sub_iff_right]
    exact inter_eq_right.mpr (fun _ hx => le_trans hx hti.2)
  change (∫ x in layerRegion D d (fun _ => 1) 0 (t - c), w x) = _
  rw [he]

theorem continuousOn_convex_sublevel_volumeReal (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < a) (hb : IsCompact {x | f x ≤ b}) :
    ContinuousOn (fun t => volume.real {x | f x ≤ t}) (Icc a b) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    continuousOn_convex_sublevel_integral hf hc hp hb (w := fun _ => 1)
      (integrableOn_const hb.measure_ne_top)

theorem continuousOn_convex_sublevel_volume (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < a) (hb : IsCompact {x | f x ≤ b}) :
    ContinuousOn (fun t => volume {x | f x ≤ t}) (Icc a b) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_convex_sublevel_volumeReal hf hc hp hb)).congr ?_
  intro t ht
  exact (ENNReal.ofReal_toReal (measure_ne_top_of_subset
    (show {x | f x ≤ t} ⊆ {x | f x ≤ b} from fun _ hx => le_trans hx ht.2)
    hb.measure_ne_top)).symm

/-- An arbitrary target between the endpoint volumes is attained exactly. -/
theorem exists_convex_sublevel_volume (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < a) (hb : IsCompact {x | f x ≤ b}) (hab : a ≤ b)
    {v : ENNReal} (hl : volume {x | f x ≤ a} ≤ v) (hu : v ≤ volume {x | f x ≤ b}) :
    ∃ t ∈ Icc a b, volume {x | f x ≤ t} = v :=
  intermediate_value_Icc hab (continuousOn_convex_sublevel_volume hf hc hp hb) ⟨hl, hu⟩

/-- Inclusion suffices for selecting the desired volume. The sandwiched set
need not itself be convex, compact, or even measurable. -/
theorem exists_equal_volume_convex_sublevel (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hp : f p < a) (hb : IsCompact {x | f x ≤ b}) (hab : a ≤ b)
    {K : Set (Model.X n)} (hl : {x | f x ≤ a} ⊆ K) (hu : K ⊆ {x | f x ≤ b}) :
    ∃ t ∈ Icc a b, volume {x | f x ≤ t} = volume K :=
  exists_convex_sublevel_volume hf hc hp hb hab (measure_mono hl) (measure_mono hu)

end Crossing.Contact
end
