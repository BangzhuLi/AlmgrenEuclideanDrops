import Frontier.ChartBallSlice
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.FieldSimp
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace LiMath.Measure.FlatHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set X} {p : X → V} {d : ℕ} {a : ℝ}

/-- Lebesgue density in real-valued power normalization, with the
radius scaled by any fixed positive factor. Dimension zero is allowed. -/
theorem ae_scaled_ball_density (hd : Module.finrank ℝ V = d)
    (ha : 0 < a) (U : Set V) :
    ∀ᵐ y ∂volume.restrict U, Tendsto
      (fun r : ℝ => volume.real (U ∩ closedBall y (a*r)) / r^d)
      (𝓝[>] 0) (𝓝 (volume.real (closedBall (0 : V) 1) * a^d)) := by
  have ht : Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
          nhdsWithin_le_nhds).const_mul a
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos ha hr
  have hw : 0 < volume.real (closedBall (0 : V) 1) :=
    ENNReal.toReal_pos
      ((measure_ball_pos volume (0 : V) one_pos).trans_le
        (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume U] with y hy
  have h := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hy.comp ht)).mul_const
    (volume.real (closedBall (0 : V) 1) * a^d)
  rw [ENNReal.toReal_one,one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  simp only [Function.comp_apply,ENNReal.toReal_div,← measureReal_def]
  rw [Measure.addHaar_real_closedBall' volume y (mul_pos ha hr').le,hd,mul_pow]
  field_simp

/-- Calibrated Hausdorff mass in any compact bi-Lipschitz chart.
The lower tolerance need not be uniform in the base point. The upper
bound in fact holds at every point and at all nonnegative radii. -/
theorem chart_ae_density_bounds (hd : Module.finrank ℝ V = d)
    (hs : IsCompact S) (hp : LipschitzOnWith 1 p S) (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y)) :
    ∀ᵐ x ∂(ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict S,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
        (volume.real (closedBall (0 : V) 1) * a ^ d - ε) * r ^ d ≤
          (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).real (S ∩ closedBall x r) ∧
        (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).real (S ∩ closedBall x r) ≤
          (volume.real (closedBall (0 : V) 1) * a⁻¹ ^ d) * r ^ d := by
  filter_upwards [chart_pullback_ae hd hs hp ha hl (ae_scaled_ball_density hd ha (p '' S)),
    ae_restrict_mem hs.measurableSet] with x hx hxS
  intro ε hε
  filter_upwards [hx.eventually_const_lt (sub_lt_self _ hε),self_mem_nhdsWithin] with r hr hr0
  have hpos : 0 < r := hr0
  obtain ⟨L,U⟩ := chart_ball_slice_bounds hd hp ha hl hxS hpos.le
  exact ⟨((lt_div_iff₀ (pow_pos hpos d)).mp hr).le.trans L,U⟩

end LiMath.Measure.FlatHausdorff
