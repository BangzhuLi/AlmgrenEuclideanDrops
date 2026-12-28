import Frontier.ChartHausdorff
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace LiMath.Measure.FlatHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set X} {p : X → V} {d : ℕ} {a : ℝ}

/-- Full-measure properties on a projected compact set pull back to
almost every point of the chart, with respect to Hausdorff measure.
The predicate itself need not be measurable. -/
theorem chart_pullback_ae (hd : Module.finrank ℝ V = d)
    (hs : IsCompact S) (hp : LipschitzOnWith 1 p S) (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y))
    {P : V → Prop} (h : ∀ᵐ y ∂volume.restrict (p '' S), P y) :
    ∀ᵐ x ∂(ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict S, P (p x) := by
  have him := (hs.image_of_continuousOn hp.continuousOn).measurableSet
  rw [ae_iff,Measure.restrict_apply' him] at h
  rw [ae_iff,Measure.restrict_apply' hs.measurableSet,Measure.smul_apply,smul_eq_mul]
  let T := {x | ¬ P (p x)} ∩ S
  have hsub : p '' T ⊆ {y | ¬P y} ∩ p '' S := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨hx.1,mem_image_of_mem _ hx.2⟩
  have hub := (chart_volume_bounds hd hp ha hl (show T ⊆ S from inter_subset_right)).2
  rw [measure_mono_null hsub h,mul_zero] at hub
  exact le_zero_iff.mp hub

/-- Ball inclusions and the distortion of calibrated Hausdorff
measure compared to projected volume, at every point of the chart. -/
theorem chart_ball_slice_bounds (hd : Module.finrank ℝ V = d)
    (hp : LipschitzOnWith 1 p S) (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y))
    {x : X} (hx : x ∈ S) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((p '' S) ∩ closedBall (p x) (a*r)) ≤
      (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).real (S ∩ closedBall x r) ∧
    (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).real (S ∩ closedBall x r) ≤
      (volume.real (closedBall (0 : V) 1) * a⁻¹ ^ d) * r ^ d := by
  let T := S ∩ closedBall x r
  have hlow : (p '' S) ∩ closedBall (p x) (a*r) ⊆ p '' T := by
    rintro z ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,⟨hy,mem_closedBall.mpr (le_of_mul_le_mul_left
      ((hl y hy x hx).trans (mem_closedBall.mp hz)) ha)⟩,rfl⟩
  have hupp : p '' T ⊆ closedBall (p x) r := by
    rintro z ⟨y,hy,rfl⟩
    exact mem_closedBall.mpr ((hp.dist_le_mul y hy.1 x hx).trans
      (by simpa only [NNReal.coe_one,one_mul] using mem_closedBall.mp hy.2))
  obtain ⟨L,U⟩ := chart_volume_bounds hd hp ha hl (show T ⊆ S from inter_subset_left)
  have hL := (measure_mono hlow).trans L
  have hU := U.trans (mul_le_mul_right (measure_mono (μ := volume) hupp) _)
  have hfin : (ENNReal.ofReal a⁻¹)^d * volume (closedBall (p x) r) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_closedBall_lt_top.ne
  constructor
  · rw [Measure.real,Measure.real,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hU) hL
  · rw [Measure.real,Measure.smul_apply,smul_eq_mul]
    refine (ENNReal.toReal_mono hfin hU).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
      ← measureReal_def,Measure.addHaar_real_closedBall' _ _ hr,hd]
    ring

end LiMath.Measure.FlatHausdorff
