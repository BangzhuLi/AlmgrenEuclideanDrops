module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Localization on the support. No disjointness of neighborhoods is used. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.OT

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem local_probability (π : Measure X) [IsFiniteMeasure π] {a : X}
    (ha : a ∈ π.support) (n : ℕ) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ (∃ c : ℝ≥0, ρ ≤ c • π) ∧
      ∀ᵐ x ∂ρ, dist x a < radius n := by
  let s := Metric.ball a (radius n)
  have hs : MeasurableSet s := measurableSet_ball
  have hpos : 0 < π s := (Measure.mem_support_iff_forall _).mp ha s
    (Metric.ball_mem_nhds a (by unfold radius; positivity))
  let c := ((π s)⁻¹).toNNReal
  refine ⟨c • π.restrict s, ⟨?_⟩, ⟨c, ?_⟩, ?_⟩
  · change ((c : ℝ≥0∞) • π.restrict s) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    unfold c
    rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hpos.ne')]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)
  · refine Measure.le_iff.mpr fun t _ => ?_
    change ((c : ℝ≥0∞) • π.restrict s) t ≤ ((c : ℝ≥0∞) • π) t
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self t) (by positivity)
  · exact ae_smul_measure (ae_restrict_mem hs) _

theorem expectation_limit {ρ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ρ n)]
    {a : X} (hρ : ∀ n, ∀ᵐ x ∂ρ n, dist x a < radius n)
    {f : X → ℝ} (hf : Continuous f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂ρ n) atTop (𝓝 (f a)) := by
  obtain ⟨C, hC⟩ := hb
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a))
    (ε / 2) (half_pos hε)
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  have hfi : Integrable f (ρ n) := (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ hC)
  have h : ∀ᵐ x ∂ρ n, ‖f x - f a‖ ≤ ε / 2 := by
    filter_upwards [hρ n] with x hx
    rw [← dist_eq_norm]
    exact (hd (hx.trans hn)).le
  have hbound := norm_integral_le_of_norm_le_const (f := fun x => f x - f a) h
  rw [integral_sub hfi (integrable_const _), integral_const] at hbound
  simp only [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using hbound : ‖(∫ x, f x ∂ρ n) - f a‖ ≤ ε / 2)
    (half_lt_self hε)

end Crossing.OT
