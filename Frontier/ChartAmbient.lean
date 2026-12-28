import Frontier.OverlapBall
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace LiMath.Measure.FlatHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set X} {p : X → V} {d : ℕ} {a : ℝ}

/-- A compact bi-Lipschitz chart has finite calibrated measure, even
when the ambient measure is not locally finite. -/
theorem chart_measure_finite (hd : Module.finrank ℝ V = d)
    (hs : IsCompact S) (hp : LipschitzOnWith 1 p S) (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y)) :
    IsFiniteMeasure ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict S) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul]
  exact (chart_volume_bounds hd hp ha hl (Subset.rfl : S ⊆ S)).2.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
      (hs.image_of_continuousOn hp.continuousOn).measure_lt_top)

variable [SecondCountableTopology X] [HasBesicovitchCovering X] {U : Set X}

/-- Along the overlap with a chart it is the full restricted measure
on U whose density is controlled. No inclusion of the chart in U is needed. -/
theorem chart_ae_ambient_density_bounds (hd : Module.finrank ℝ V = d)
    (hs : IsCompact S) (hp : LipschitzOnWith 1 p S) (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y))
    (hu : MeasurableSet U)
    [IsFiniteMeasure ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U)] :
    ∀ᵐ x ∂((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U).restrict S,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
        volume.real (closedBall (0 : V) 1) * a ^ d - ε ≤
          ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U).real
            (closedBall x r) / r ^ d ∧
        ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U).real
          (closedBall x r) / r ^ d ≤ volume.real (closedBall (0 : V) 1) * a⁻¹ ^ d + ε := by
  let μ : Measure X := ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)
  let : IsFiniteMeasure (μ.restrict S) := chart_measure_finite hd hs hp ha hl
  have hm : (μ.restrict U).restrict S ≤ μ.restrict S :=
    Measure.restrict_mono_measure Measure.restrict_le_self _
  have hchart := chart_ae_density_bounds hd hs hp ha hl
  filter_upwards [ae_overlap_ball_ratio μ hs.measurableSet hu,
    hchart.filter_mono (ae_mono hm)] with x hratio hshape
  let L := volume.real (closedBall (0 : V) 1) * a ^ d
  let H := volume.real (closedBall (0 : V) 1) * a⁻¹ ^ d
  intro ε hε
  have ht₁ := hratio.mul_const (L - ε / 2)
  have ht₂ := hratio.mul_const H
  rw [one_mul] at ht₁ ht₂
  filter_upwards [hshape (ε/2) (half_pos hε),
    ht₁.eventually_const_lt (show L - ε < L - ε / 2 by linarith),
    ht₂.eventually_lt_const (show H < H + ε by linarith),
    hratio.eventually_const_lt zero_lt_one,self_mem_nhdsWithin] with r h hl' hu' hr hr'
  let Y := (μ.restrict U).real (closedBall x r)
  let Z := (μ.restrict S).real (closedBall x r)
  have hpos : 0 < r^d := pow_pos (show 0 < r from hr') d
  have hz : Z ≠ 0 := by
    change 0 < Y / Z at hr
    intro hzero
    simp [hzero] at hr
  have hi : Z = μ.real (S ∩ closedBall x r) := by
    unfold Z
    rw [measureReal_def,measureReal_def,Measure.restrict_apply' hs.measurableSet,inter_comm]
  change (L - ε / 2) * r ^ d ≤ μ.real (S ∩ closedBall x r) ∧
    μ.real (S ∩ closedBall x r) ≤ H * r ^ d at h
  rw [← hi] at h
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mpr h.1) hr.le
  have hmul' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr h.2) hr.le
  have heq : Y / Z * (Z / r ^ d) = Y / r ^ d := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hz]
  exact ⟨(hl'.le.trans hmul).trans_eq heq,heq.symm.trans_le (hmul'.trans hu'.le)⟩

end LiMath.Measure.FlatHausdorff
