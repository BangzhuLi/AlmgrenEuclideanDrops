import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
The calibration of the diameter convention for Hausdorff measure is fixed
on one Euclidean model. The same factor then works on every isometric
image, including affine planes and the zero-dimensional case.
-/

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal
noncomputable section

namespace LiMath.Measure.FlatHausdorff

/-- The ratio of volume to unnormalised Hausdorff measure on the
standard d-dimensional Euclidean space. -/
def factor (d : ℕ) : ℝ :=
  ↑(Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (hausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))))

theorem factor_pos (d : ℕ) : 0 < factor d :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (hausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))

/-- The calibration uses Haar uniqueness, so no formula for the volume of
the unit ball or equality assumption about a covering is needed. -/
theorem smul_hausdorff_eq_volume (d : ℕ) :
    ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ : Measure V := hausdorffMeasure (Module.finrank ℝ V)
  have hd : Module.finrank ℝ V = d := by simp [V]
  have eq : (volume : Measure V) = Measure.addHaarScalarFactor volume μ •
      hausdorffMeasure (Module.finrank ℝ V) :=
    Measure.isAddLeftInvariant_eq_smul volume μ
  rw [hd] at eq
  rw [factor, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul]
  exact eq.symm

/-- The equivalent inverse relation for the unnormalised convention. -/
theorem hausdorff_eq_inv_smul_volume (d : ℕ) :
    hausdorffMeasure (d : ℝ) = (ENNReal.ofReal (factor d))⁻¹ •
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← smul_hausdorff_eq_volume d, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (factor_pos d)).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- In dimension zero both measures have unit mass on the single point. -/
theorem factor_zero : factor 0 = 1 := by
  have eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 0)) => μ {0})
    (smul_hausdorff_eq_volume 0)
  change (ENNReal.ofReal (factor 0) • hausdorffMeasure ((0 : ℕ) : ℝ))
    ({0} : Set (EuclideanSpace ℝ (Fin 0))) = volume {0} at eq
  rw [Measure.smul_apply, smul_eq_mul, Nat.cast_zero, hausdorffMeasure_zero_singleton, mul_one,
    volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_singleton _)] at eq
  simpa only [ENNReal.toReal_ofReal (factor_pos 0).le, ENNReal.toReal_one] using
    congrArg ENNReal.toReal eq

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {d : ℕ}

/-- For any isometric embedding, the full calibrated measure restricted to
its image is the pushforward of Lebesgue measure on the model space. -/
theorem map_volume {f : EuclideanSpace ℝ (Fin d) → Y} (hf : Isometry f) :
    Measure.map f volume =
      (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict (range f) := by
  rw [← smul_hausdorff_eq_volume d, Measure.map_smul _ hf.continuous.measurable.aemeasurable,
    hf.map_hausdorffMeasure (.inl (by positivity)), Measure.restrict_smul]

/-- Setwise calibration holds for arbitrary subsets of the model. -/
theorem image_volume {f : EuclideanSpace ℝ (Fin d) → Y} (hf : Isometry f)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (factor d) * hausdorffMeasure (d : ℝ) (f '' s) = volume s := by
  rw [hf.hausdorffMeasure_image (.inl (by positivity)), ← smul_hausdorff_eq_volume d,
    Measure.smul_apply, smul_eq_mul]

/-- The same calibration works intrinsically on any finite-dimensional
real Hilbert space of the given dimension. -/
theorem smul_hausdorff_eq_volume_of_finrank {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : Module.finrank ℝ V = d) :
    ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ) = (volume : Measure V) := by
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  have h := map_volume e.symm.isometry
  rw [e.symm.measurePreserving.map_eq, e.symm.surjective.range_eq, Measure.restrict_univ] at h
  exact h.symm

end LiMath.Measure.FlatHausdorff
end
