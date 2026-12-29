module

public import Frontier.BregmanAE
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ}
  {π : Measure (Model.X n × Model.X n)}

/-- A continuous lower bound on the Bregman cost at differentiability
points of the first variable. -/
def bregmanMidpointGap (g : Model.X n → ℝ) (z : Model.X n × Model.X n) : ℝ :=
  g z.1 + g z.2 - 2 * g ((1/2 : ℝ) • z.1 + (1/2 : ℝ) • z.2)

theorem bregmanMidpointGap_continuous (hg : ConvexOn ℝ univ g) :
    Continuous (bregmanMidpointGap g) := by
  have hc := hg.locallyLipschitz.continuous
  unfold bregmanMidpointGap
  fun_prop

theorem bregmanMidpointGap_pos (hg : StrictConvexOn ℝ univ g)
    {z : Model.X n × Model.X n} (hne : z.1 ≠ z.2) : 0 < bregmanMidpointGap g z := by
  have h : g ((1/2 : ℝ) • z.1 + (1/2 : ℝ) • z.2) <
      (1/2 : ℝ) * g z.1 + (1/2 : ℝ) * g z.2 :=
    hg.2 (mem_univ _) (mem_univ _) hne (by norm_num) (by norm_num) (by norm_num)
  unfold bregmanMidpointGap
  linarith only [h]

theorem bregmanMidpointGap_le (hg : ConvexOn ℝ univ g)
    {z : Model.X n × Model.X n} (hx : DifferentiableAt ℝ g z.1) :
    bregmanMidpointGap g z ≤ bregmanCost g z := by
  let m := (1/2 : ℝ) • z.1 + (1/2 : ℝ) • z.2
  have hs : g z.1 + inner ℝ (gradient g z.1) (m-z.1) ≤ g m :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hx.hasFDerivAt m (mem_univ _)
  have he : m - z.1 = (1/2 : ℝ) • (z.2 - z.1) := by unfold m; module
  rw [he, real_inner_smul_right] at hs
  unfold bregmanMidpointGap bregmanCost Model.linearCost
  unfold m at hs
  linarith only [hs]

/-- A single positive lower bound on K × F applies to the infimum
over all couplings. F is tested using just the second marginal. -/
theorem bregman_lower_of_midpoint_gap (hg : ConvexOn ℝ univ g) (hk : MeasurableSet K)
    (hF : MeasurableSet F) (hsub : F ⊆ E) {c : ℝ}
    (hc : ∀ z ∈ K ×ˢ F, c ≤ bregmanMidpointGap g z) :
    ENNReal.ofReal c * volume F ≤ Model.bregman g K E := by
  unfold Model.bregman
  refine le_iInf fun π => le_iInf fun hπ => ?_
  let S : Set (Model.X n × Model.X n) := Prod.snd ⁻¹' F
  have hS : MeasurableSet S := measurable_snd hF
  have hmass : π S = volume F := by
    rw [← Measure.map_apply measurable_snd hF, hπ.2.2, Measure.restrict_apply hF,
      inter_eq_left.mpr hsub]
  have hx : ∀ᵐ z ∂π, z.1 ∈ K := by
    apply ae_of_ae_map (measurable_fst.aemeasurable (μ := π))
    rw [hπ.2.1]
    exact ae_restrict_mem hk
  calc
    _ = ∫⁻ z, S.indicator (fun _ => ENNReal.ofReal c) z ∂π := by
      rw [lintegral_indicator hS, setLIntegral_const, hmass]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hx, coupling_differentiable_ae hg hπ] with z hz hd
      by_cases hy : z ∈ S
      · rw [indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal ((hc z ⟨hz,hy⟩).trans (bregmanMidpointGap_le hg hd))
      · rw [indicator_of_notMem hy]
        exact bot_le

/-- A compact positive-mass part of the target disjoint from K forces
strict positivity, even if no optimal plan is known to exist. -/
theorem bregman_pos_of_compact_target (hg : StrictConvexOn ℝ univ g)
    (hk : IsCompact K) (hne : K.Nonempty)
    (hF : IsCompact F) (hsub : F ⊆ E \ K) (hpos : 0 < volume F) :
    0 < Model.bregman g K E := by
  obtain ⟨z,hz,hmin⟩ := (hk.prod hF).exists_isMinOn
    (hne.prod (nonempty_of_measure_ne_zero hpos.ne'))
    (bregmanMidpointGap_continuous hg.convexOn).continuousOn
  have hneq : z.1 ≠ z.2 := fun e => (hsub hz.2).2 (e ▸ hz.1)
  have hgap := bregmanMidpointGap_pos hg hneq
  exact (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hgap).ne' hpos.ne')).trans_le
    (bregman_lower_of_midpoint_gap hg.convexOn hk.measurableSet hF.measurableSet
      (fun _ hy => (hsub hy).1) (fun _ hw => hmin hw))

/-- Vanishing of the infimum itself implies equality for a strictly
convex potential. The competitor may be unbounded. -/
theorem strict_sets_eq_of_bregman_zero (hg : StrictConvexOn ℝ univ g)
    (hk : IsCompact K) (hE : MeasurableSet E) (hm : volume E = volume K)
    (hz : Model.bregman g K E = 0) : E =ᵐ[volume] K := by
  refine ae_eq_of_ae_subset_of_measure_ge (ae_le_set.mpr ?_) hm.ge hE.nullMeasurableSet
    hk.measure_ne_top
  by_contra h
  have hp := pos_iff_ne_zero.mpr h
  have hkpos : 0 < volume K := by
    rw [← hm]
    exact hp.trans_le (measure_mono Set.sdiff_subset)
  obtain ⟨F,hsub,hF,hpos⟩ := (hE.diff hk.measurableSet).exists_lt_isCompact_of_ne_top
    ((measure_mono Set.sdiff_subset).trans_lt (hm.trans_lt hk.measure_lt_top)).ne hp
  exact (bregman_pos_of_compact_target hg hk (nonempty_of_measure_ne_zero hkpos.ne')
    hF hsub hpos).ne' hz

end Crossing.Contact
end
