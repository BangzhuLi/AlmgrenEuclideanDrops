import Frontier.ReducedTilt
import Frontier.IndicatorGradient

/-! Tilt controls the error in replacing the integrated exterior normal
with its value at the center, uniformly over compactly supported tests. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {ε : ℝ}

theorem reduced_test_tilt (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ F : Model.X n → ℝ,
      ContDiff ℝ 1 F → HasCompactSupport F → (∀ y, F y ∈ Icc (0:ℝ) 1) →
      Function.support F ⊆ ball x (4*r) →
      |(∫ y, F y ∂perimeterMeasure E) - (∫ y in E, fderiv ℝ F y (outerNormal E x))| ≤
        ε * r^(n-1) := by
  let μ := perimeterMeasure E
  let v := outerNormal E x
  have hN := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  have hu : ‖v‖ = 1 := (reduced_normal_limit hx).1
  have hi : Integrable (outerNormal E) μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' hN.measurable.aestronglyMeasurable
      (hN.unit.mono fun _ hy => hy.le)
  have hj := (hi.sub (integrable_const v)).norm
  filter_upwards [reduced_tilt_mul_le hn he hv hx (show (0:ℝ) < 4 by norm_num) hε]
    with r h
  intro F hd hc hb hs
  have hF : Integrable F μ := hd.continuous.integrable_of_hasCompactSupport hc
  have hFn : Integrable (fun y => F y * inner ℝ v (outerNormal E y)) μ :=
    (((innerSL ℝ v).integrable_comp hi).bdd_mul hd.continuous.aestronglyMeasurable
      (show ∀ᵐ y ∂μ, ‖F y‖ ≤ 1 from ae_of_all _ fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1]; exact (hb y).2))
  have heq := indicatorGradient_test hn he hv hd hc v
  simp only [inner_neg_right,mul_neg,integral_neg,neg_inj] at heq
  change |(∫ y, F y ∂μ) - (∫ y in E, fderiv ℝ F y v)| ≤ _
  rw [← heq,← integral_sub hF hFn,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) (le_trans ?_ h)
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_mono (hF.sub hFn).norm (hj.indicator measurableSet_closedBall)
  intro y
  by_cases hy : y ∈ closedBall x (4*r)
  · rw [indicator_of_mem hy]
    change ‖F y - F y * inner ℝ v (outerNormal E y)‖ ≤ ‖outerNormal E y - v‖
    have hsub : F y - F y * inner ℝ v (outerNormal E y) =
        -(F y * inner ℝ v (outerNormal E y - v)) := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hu]; ring
    rw [hsub,norm_neg,norm_mul]
    refine (mul_le_mul_of_nonneg_right (show ‖F y‖ ≤ 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1]; exact (hb y).2) (norm_nonneg _)).trans ?_
    rw [one_mul,Real.norm_eq_abs]
    simpa only [hu,one_mul] using abs_real_inner_le_norm v (outerNormal E y - v)
  · have hy' : F y = 0 := by
      by_contra hne
      exact hy (ball_subset_closedBall (hs hne))
    simp [indicator_of_notMem hy,hy']

end Crossing.Contact
end
