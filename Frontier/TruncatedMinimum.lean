module

public import Frontier.MomentGap

@[expose] public section

/-! Attainment of a truncated second moment, with no moment assumptions on the
displacement law. The distribution may live on any finite measure space. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
  [ProperSpace V]
  {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → V}

/-- A fixed shift at infinity costs the full mass, including for heavy-tailed laws. -/
theorem truncated_shift_at_infty (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun u : V => ∫ x, min 1 (‖f x - u‖ ^ 2) ∂μ) (cocompact V)
      (𝓝 (∫ _x, (1 : ℝ) ∂μ)) := by
  have : (cocompact V).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : V)]
    infer_instance
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    (integrable_const _) (ae_of_all μ fun x => ?_)
  · exact (show Continuous (fun z : V => min 1 (‖z - u‖ ^ 2)) by fun_prop).comp_aestronglyMeasurable hf
  · exact ae_of_all μ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (‖f x‖ + 1))]
      with u hu
    have h : 1 ≤ ‖f x - u‖ := by
      rw [norm_sub_rev]
      exact le_trans (by linarith : 1 ≤ ‖u‖ - ‖f x‖) (norm_sub_norm_le u (f x))
    exact (min_eq_left (by nlinarith : 1 ≤ ‖f x - u‖ ^ 2)).symm

theorem exists_truncated_shift (hf : AEStronglyMeasurable f μ) :
    ∃ u : V, ∀ v : V, (∫ x, min 1 (‖f x - u‖ ^ 2) ∂μ) ≤
      ∫ x, min 1 (‖f x - v‖ ^ 2) ∂μ := by
  let F (u : V) (x : Ω) := min 1 (‖f x - u‖ ^ 2)
  let q (u : V) := ∫ x, F u x ∂μ
  let m := ∫ _x, (1 : ℝ) ∂μ
  have hm (u : V) : AEStronglyMeasurable (F u) μ :=
    (show Continuous (fun z : V => min 1 (‖z - u‖ ^ 2)) by fun_prop).comp_aestronglyMeasurable hf
  have h1 (u : V) : ∀ᵐ x ∂μ, ‖F u x‖ ≤ 1 := ae_of_all μ fun x => by
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _
  have hc : Continuous q := continuous_of_dominated hm h1 (integrable_const _) <|
    ae_of_all μ fun x => by unfold F; fun_prop
  by_cases h : ∃ u, q u < m
  · obtain ⟨u,hu⟩ := h
    have ht : Tendsto q (cocompact V) (𝓝 m) := truncated_shift_at_infty hf
    obtain ⟨S,hS,hout⟩ := mem_cocompact.mp (ht.eventually (lt_mem_nhds hu))
    have huS : u ∈ S := by
      by_contra hn
      exact (lt_irrefl (q u)) (hout hn)
    obtain ⟨w,_,hw⟩ := hS.exists_isMinOn ⟨u,huS⟩ hc.continuousOn
    refine ⟨w,fun v => ?_⟩
    by_cases hv : v ∈ S
    · exact hw hv
    · exact (hw huS).trans (le_of_lt (hout hv))
  · refine ⟨0,fun v => le_trans (b := m) ?_ (not_lt.mp fun hv => h ⟨v,hv⟩)⟩
    exact integral_mono ((integrable_const _).mono' (hm 0) (h1 0)) (integrable_const _)
      (fun x => min_le_left _ _)

end Crossing.Contact
