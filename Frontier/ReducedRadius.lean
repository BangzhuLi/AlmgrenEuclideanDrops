import Frontier.ReducedBall
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Measurability at each radius and continuity from above for
closed-ball averages, even when spheres carry mass. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal MeasureTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    {N : Model.X n → Model.X n} {x : Model.X n}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Model.X n → Y}

theorem reduced_ball_integral_measurable [MeasurableSpace Y] [BorelSpace Y]
    (hf : StronglyMeasurable f)
    (r : ℝ) (μ : Measure (Model.X n)) [IsFiniteMeasure μ] :
    Measurable (fun x => ∫ y in closedBall x r, f y ∂μ) := by
  have h : MeasurableSet {z : Model.X n × Model.X n | dist z.2 z.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hI := ((hf.comp_measurable measurable_snd).indicator h).integral_prod_right' (ν := μ)
  simp_rw [← integral_indicator measurableSet_closedBall]
  exact hI.measurable

theorem reduced_ball_mean_measurable (hN : Measurable N)
    (r : ℝ) (μ : Measure (Model.X n)) [IsFiniteMeasure μ] :
    Measurable (fun x => ⨍ y in closedBall x r, N y ∂μ) := by
  have hm : Measurable (fun x => μ.real (closedBall x r)) := by
    have hi := reduced_ball_integral_measurable
      (f := fun _ : Model.X n => (1:ℝ)) stronglyMeasurable_const r μ
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hi
  simp_rw [setAverage_eq]
  exact hm.inv.smul (reduced_ball_integral_measurable hN.stronglyMeasurable r μ)

omit [IsFiniteMeasure μ] in
theorem reduced_ball_integral_right (hi : Integrable f μ) (x : Model.X n) (r : ℝ) :
    Tendsto (fun s => ∫ y in closedBall x s, f y ∂μ) (𝓝[>] r)
      (𝓝 (∫ y in closedBall x r, f y ∂μ)) := by
  simp_rw [← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall fun _ => (hi.indicator measurableSet_closedBall).1)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    hi.norm ?_
  filter_upwards with y
  apply tendsto_const_nhds.congr'
  by_cases hy : y ∈ closedBall x r
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem hy,indicator_of_mem
      (closedBall_subset_closedBall (show r < s from hs).le hy)]
  · have h : r < dist y x := lt_of_not_ge (mt mem_closedBall.mpr hy)
    filter_upwards [Ioo_mem_nhdsGT h] with s hs
    rw [indicator_of_notMem hy,indicator_of_notMem
      (show y ∉ closedBall x s from mt mem_closedBall.mp hs.2.not_ge)]

theorem reduced_ball_mean_right (hi : Integrable N μ) (hx : x ∈ μ.support)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s => ⨍ y in closedBall x s, N y ∂μ) (𝓝[>] r)
      (𝓝 (⨍ y in closedBall x r, N y ∂μ)) := by
  have hm : Tendsto (fun s => μ.real (closedBall x s)) (𝓝[>] r)
      (𝓝 (μ.real (closedBall x r))) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      reduced_ball_integral_right (μ := μ) (integrable_const (1:ℝ)) x r
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)
  have hp' : 0 < μ.real (closedBall x r) := ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  simp_rw [setAverage_eq]
  exact (hm.inv₀ hp'.ne').smul (reduced_ball_integral_right hi x r)

end Crossing.Contact
end
