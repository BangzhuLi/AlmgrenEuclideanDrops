import Frontier.FlatHausdorff

/-! A two-sided comparison on arbitrary subsets of a Lipschitz chart, with the
volume of the image computed in the target Euclidean space. The inverse
Lipschitz bound is imposed only on the given subset. -/

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

namespace LiMath.Measure.FlatHausdorff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S T : Set X} {a : ℝ} {d : ℕ}

theorem lower_lipschitz_hausdorff_image
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : X → Y} (ha : 0 < a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y)) (ht : T ⊆ S) :
    hausdorffMeasure (d : ℝ) T ≤ (ENNReal.ofReal a⁻¹) ^ d * hausdorffMeasure (d : ℝ) (p '' T) := by
  let L : ℝ≥0 := ⟨a⁻¹, by positivity⟩
  have hanti : AntilipschitzWith L (p ∘ (Subtype.val : T → X)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x.val y.val ≤ a⁻¹ * dist (p x.val) (p y.val)
    exact (le_inv_mul_iff₀ ha).mpr (hl x.val (ht x.property) y.val (ht y.property))
  have h0 : (0 : ℝ) ≤ d := by positivity
  have h1 := (isometry_subtype_coe (s := T)).hausdorffMeasure_image (.inl h0) univ
  rw [Subtype.coe_image_univ] at h1
  have h2 := hanti.le_hausdorffMeasure_image h0 univ
  rw [image_comp, Subtype.coe_image_univ, ENNReal.rpow_natCast, ← h1] at h2
  have hL : ENNReal.ofReal a⁻¹ = (L : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := L)
  rw [hL]
  exact h2

/-- Volume on the d-dimensional target and calibrated Hausdorff measure
on the source are compared on every subset, even in dimension zero. -/
theorem chart_volume_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : Module.finrank ℝ V = d) {p : X → V} (hp : LipschitzOnWith 1 p S)
    (ha : 0 < a) (hl : ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y))
    (ht : T ⊆ S) :
    volume (p '' T) ≤ ENNReal.ofReal (factor d) * hausdorffMeasure (d : ℝ) T ∧
    ENNReal.ofReal (factor d) * hausdorffMeasure (d : ℝ) T ≤
      (ENNReal.ofReal a⁻¹) ^ d * volume (p '' T) := by
  rw [← smul_hausdorff_eq_volume_of_finrank hd, Measure.smul_apply, smul_eq_mul]
  constructor
  · have h := (hp.mono ht).hausdorffMeasure_image_le (show (0 : ℝ) ≤ d by positivity)
    rw [ENNReal.coe_one, ENNReal.rpow_natCast, one_pow, one_mul] at h
    exact mul_le_mul_right h _
  · rw [mul_left_comm ((ENNReal.ofReal a⁻¹) ^ d)]
    exact mul_le_mul_right (lower_lipschitz_hausdorff_image ha hl ht) _

end LiMath.Measure.FlatHausdorff
