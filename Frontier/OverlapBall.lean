import Frontier.ChartDensity
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace LiMath.Measure.FlatHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set X} {p : X → V} {d : ℕ} {a : ℝ}

variable [SecondCountableTopology X] [HasBesicovitchCovering X]

/-- Two restrictions of a common measure, both finite, have equal ball
mass asymptotics almost everywhere on their overlap. The ambient measure
may fail to be locally finite. -/
theorem ae_overlap_ball_ratio (μ : Measure X) {U : Set X} (hs : MeasurableSet S)
    (hu : MeasurableSet U) [IsFiniteMeasure (μ.restrict U)]
    [IsFiniteMeasure (μ.restrict S)] :
    ∀ᵐ x ∂(μ.restrict U).restrict S, Tendsto
      (fun r : ℝ => (μ.restrict U).real (closedBall x r) /
        (μ.restrict S).real (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
  have hsU := Besicovitch.ae_tendsto_measure_inter_div (μ.restrict S) U
  rw [Measure.restrict_restrict hu, inter_comm U S,← Measure.restrict_restrict hs] at hsU
  filter_upwards [hsU,Besicovitch.ae_tendsto_measure_inter_div (μ.restrict U) S]
    with x hsU' huS'
  let G := fun r : ℝ => (μ.restrict (S ∩ U)).real (closedBall x r)
  have hh : Tendsto (fun r => G r / (μ.restrict S).real (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hsU'
    rw [ENNReal.toReal_one] at ht
    refine ht.congr fun r => ?_
    have h : μ.restrict (S ∩ U) = (μ.restrict S).restrict U := by
      rw [Measure.restrict_restrict hu, inter_comm]
    simp only [Function.comp_apply,ENNReal.toReal_div,G,measureReal_def,h,
      Measure.restrict_apply' hu,inter_comm U (closedBall x r)]
  have hf : Tendsto (fun r => G r / (μ.restrict U).real (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp huS'
    rw [ENNReal.toReal_one] at ht
    refine ht.congr fun r => ?_
    have h : μ.restrict (S ∩ U) = (μ.restrict U).restrict S :=
      (Measure.restrict_restrict hs).symm
    simp only [Function.comp_apply,ENNReal.toReal_div,G,measureReal_def,h,
      Measure.restrict_apply' hs,inter_comm S (closedBall x r)]
  have hd := hh.div hf one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [hf.eventually_const_lt zero_lt_one] with r hr
  have hG : G r ≠ 0 := by
    intro hzero
    simp [hzero] at hr
  change G r / (μ.restrict S).real (closedBall x r) /
    (G r / (μ.restrict U).real (closedBall x r)) = _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = (G r * (G r)⁻¹) * ((μ.restrict U).real (closedBall x r) *
        ((μ.restrict S).real (closedBall x r))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hG,one_mul]

end LiMath.Measure.FlatHausdorff
