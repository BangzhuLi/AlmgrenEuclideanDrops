import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Average

/-! Open and closed balls define the same limiting average. The comparison is
pointwise on the support, including when arbitrarily small spheres have mass. -/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal MeasureTheory
noncomputable section
namespace LiMath.Measure.BallAverages

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    {N : X → E} {x : X}

omit [PseudoMetricSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
private theorem integral_eventual_indicator {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {l : Filter ℝ} [l.IsCountablyGenerated] {A : ℝ → Set X} {S : Set X}
    (hi : Integrable f μ) (hA : ∀ r, MeasurableSet (A r)) (hS : MeasurableSet S)
    (h : ∀ y, ∀ᶠ r in l, y ∈ A r ↔ y ∈ S) :
    Tendsto (fun r => ∫ y in A r, f y ∂μ) l (𝓝 (∫ y in S, f y ∂μ)) := by
  simp_rw [← integral_indicator hS, ← integral_indicator (hA _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall fun r => (hi.indicator (hA r)).1)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    hi.norm ?_
  filter_upwards with y
  apply tendsto_const_nhds.congr'
  filter_upwards [h y] with r hr
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, indicator_of_mem (hr.mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hr.mp hy)]

omit [PseudoMetricSpace X] [BorelSpace X] in
private theorem average_eventual_indicator
    {l : Filter ℝ} [l.IsCountablyGenerated] {A : ℝ → Set X} {S : Set X}
    (hi : Integrable N μ) (hA : ∀ r, MeasurableSet (A r)) (hS : MeasurableSet S)
    (hp : 0 < μ S) (h : ∀ y, ∀ᶠ r in l, y ∈ A r ↔ y ∈ S) :
    Tendsto (fun r => ⨍ y in A r, N y ∂μ) l (𝓝 (⨍ y in S, N y ∂μ)) := by
  have hm : Tendsto (fun r => μ.real (A r)) l (𝓝 (μ.real S)) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      integral_eventual_indicator (μ := μ) (integrable_const (1 : ℝ)) hA hS h
  have hp' : 0 < μ.real S := ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  simp_rw [setAverage_eq]
  exact (hm.inv₀ hp'.ne').smul (integral_eventual_indicator hi hA hS h)

omit [NormedSpace ℝ E] in
private theorem average_transfer {F G : ℝ → E} {v : E}
    (h : ∀ r : ℝ, 0 < r → ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 r ∧ Tendsto F l (𝓝 (G r)))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 v)) : Tendsto G (𝓝[>] 0) (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp hF (ε / 2) (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ from hδ)] with r hr
  obtain ⟨l, hl, hlr, ht⟩ := h r hr.1
  have hsmall : Ioo 0 δ ∈ l := hlr (isOpen_Ioo.mem_nhds hr)
  refine lt_of_le_of_lt (le_of_tendsto (ht.dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [hsmall] with s hs
  exact (show dist (F s) v < ε / 2 from hnear hs).le

/-- Use closed balls approaching an open ball from below, and open balls
approaching a closed ball from above. No sphere-null hypothesis is needed. -/
theorem closed_iff_open [CompleteSpace E] (hi : Integrable N μ) (hx : x ∈ μ.support)
    (v : E) :
    Tendsto (fun r => ⨍ y in closedBall x r, N y ∂μ) (𝓝[>] 0) (𝓝 v) ↔
      Tendsto (fun r => ⨍ y in ball x r, N y ∂μ) (𝓝[>] 0) (𝓝 v) := by
  have hs := (Measure.mem_support_iff_forall x).mp hx
  constructor
  · apply average_transfer
    intro r hr
    refine ⟨𝓝[<] r, inferInstance, nhdsWithin_le_nhds, ?_⟩
    refine average_eventual_indicator hi (fun _ => measurableSet_closedBall)
      measurableSet_ball (hs _ (ball_mem_nhds x hr)) ?_
    intro y
    simp only [mem_closedBall, mem_ball]
    by_cases hy : dist y x < r
    · filter_upwards [Ioo_mem_nhdsLT hy] with s hs'
      exact iff_of_true hs'.1.le hy
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      exact iff_of_false ((show s < r from hs').trans_le (le_of_not_gt hy)).not_ge hy
  · apply average_transfer
    intro r hr
    refine ⟨𝓝[>] r, inferInstance, nhdsWithin_le_nhds, ?_⟩
    refine average_eventual_indicator hi (fun _ => measurableSet_ball)
      measurableSet_closedBall (hs _ (closedBall_mem_nhds x hr)) ?_
    intro y
    simp only [mem_ball, mem_closedBall]
    by_cases hy : dist y x ≤ r
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      exact iff_of_true (hy.trans_lt (show r < s from hs')) hy
    · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hy)] with s hs'
      exact iff_of_false hs'.2.not_gt hy

end LiMath.Measure.BallAverages
end
