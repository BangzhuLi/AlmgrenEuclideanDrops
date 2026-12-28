import Frontier.FlatHausdorff

/-! Exact masses of open and closed balls centred on an isometrically
embedded Euclidean space. In dimension zero and at radius zero the open
ball is empty while the closed ball has mass one. -/

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal

namespace LiMath.Measure.FlatHausdorff

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → Y}

/-- A closed ball in the ambient space cuts out a Euclidean closed ball
on the image. The formula also holds for radius zero. -/
theorem closedBall_mass (hf : Isometry f) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ))
      (closedBall (f x) r ∩ range f) =
      ENNReal.ofReal (r ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [← Measure.restrict_apply measurableSet_closedBall, ← map_volume hf,
    Measure.map_apply hf.continuous.measurable measurableSet_closedBall,
    hf.preimage_closedBall, Measure.addHaar_closedBall volume x hr]
  simp

/-- The open-ball formula uses positive radii, so no nontriviality
hypothesis on the model or the ambient space is necessary. -/
theorem ball_mass (hf : Isometry f) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ))
      (ball (f x) r ∩ range f) =
      ENNReal.ofReal (r ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [← Measure.restrict_apply measurableSet_ball, ← map_volume hf,
    Measure.map_apply hf.continuous.measurable measurableSet_ball, hf.preimage_ball]
  cases d with
  | zero =>
    have he : ball x r = ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
      ext y
      have hy : y = x := Subsingleton.elim _ _
      have hz : y = 0 := Subsingleton.elim _ _
      exact iff_of_true (hy.symm ▸ mem_ball_self hr) (hz.symm ▸ mem_ball_self zero_lt_one)
    rw [he, pow_zero, ENNReal.ofReal_one, one_mul]
  | succ k =>
    rw [Measure.addHaar_ball volume x hr.le]
    simp

/-- The real-valued version of the plane density on open balls. -/
theorem ball_mass_real (hf : Isometry f) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    factor d * (hausdorffMeasure (d : ℝ)).real (ball (f x) r ∩ range f) =
      r ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h := congrArg ENNReal.toReal (ball_mass hf x hr)
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (factor_pos d).le, ENNReal.toReal_ofReal (pow_nonneg hr.le d)] at h
  exact h

/-- The real-valued version on closed balls, including radius zero. -/
theorem closedBall_mass_real (hf : Isometry f) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    factor d * (hausdorffMeasure (d : ℝ)).real (closedBall (f x) r ∩ range f) =
      r ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h := congrArg ENNReal.toReal (closedBall_mass hf x hr)
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (factor_pos d).le, ENNReal.toReal_ofReal (pow_nonneg hr d)] at h
  exact h

end LiMath.Measure.FlatHausdorff
