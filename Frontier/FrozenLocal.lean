module

public import Frontier.FrozenRadial

@[expose] public section

/-! Interior estimate for a vector field on an open domain. The
frozen center and the evaluation point are allowed to differ. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


variable {A R : X →L[ℝ] X} {D : Set X} {M c C : ℝ} {x y : X}

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem frozen_mean_congr {U : X → X} (hb : RadialUnit μ b) (ht : 0 < t)
    (hi : closedBall y (‖R‖ * t) ⊆ D) (he : EqOn V U D) :
    frozenMean μ b R V t y = frozenMean μ b R U t y := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : b z = 0
  · rw [hz,zero_smul,zero_smul]
  have hs := (mem_ball_zero_iff.mp (hb.support hz)).le
  have hy : y + t • R z ∈ D := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
      mul_comm ‖R‖]
    exact mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs)) ht.le
  rw [he hy]

/-- A linear freezing residual at x gives quadratic mean error there,
and an explicit off-center estimate on every contained ellipsoid. -/
theorem frozen_mean_error_local (hV : LipschitzOnWith L V D) (ho : IsOpen D)
    (hb : RadialUnit μ b) (hR : R.toLinearMap.IsSymmetric)
    (hD : R.det ≠ 0) (hA : R.comp R = A) (hM : 0 ≤ M)
    (ht : 0 < t) (hi : closedBall y (‖R‖ * t) ⊆ D)
    (he : ∀ᵐ z ∂μ.restrict D, (fderiv ℝ V z).toLinearMap.IsSymmetric ∧
      |traceDiv (A ∘ V) z - c| ≤ M * ‖z-x‖) :
    ‖R (frozenMean μ b R V t y - V y)‖ ≤ M * (‖y-x‖ + ‖R‖ * t) * t := by
  obtain ⟨U,hU,hVU⟩ := hV.extend_finite_dimension
  have hy : y ∈ D := hi (mem_closedBall_self (by positivity))
  rw [frozen_mean_congr hb ht hi hVU,hVU hy]
  refine frozen_mean_error (c := c) hU hb hR hD hA (by positivity) y ht ?_
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with z hz
  intro hzc
  have hzD := hi hzc
  have hv : V =ᶠ[𝓝 z] U := by
    filter_upwards [ho.mem_nhds hzD] with w hw
    exact hVU hw
  have ha : (A ∘ V) =ᶠ[𝓝 z] (A ∘ U) := hv.fun_comp A
  have htr : traceDiv (A ∘ V) z = traceDiv (A ∘ U) z := by
    rw [traceDiv,traceDiv,ha.fderiv_eq]
  rw [← hv.fderiv_eq,← htr]
  refine ⟨(hz hzD).1,(hz hzD).2.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
  rw [add_comm,← dist_eq_norm,← dist_eq_norm]
  exact (dist_triangle z y x).trans (add_le_add (mem_closedBall.mp hzc) le_rfl)

theorem frozen_mean_error_bound (hV : LipschitzOnWith L V D) (ho : IsOpen D)
    (hb : RadialUnit μ b) (hR : R.toLinearMap.IsSymmetric)
    (hD : R.det ≠ 0) (hA : R.comp R = A) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hcoercive : ∀ u, ‖u‖ ≤ C * ‖R u‖)
    (ht : 0 < t) (hi : closedBall y (‖R‖ * t) ⊆ D)
    (he : ∀ᵐ z ∂μ.restrict D, (fderiv ℝ V z).toLinearMap.IsSymmetric ∧
      |traceDiv (A ∘ V) z - c| ≤ M * ‖z-x‖) :
    ‖frozenMean μ b R V t y - V y‖ ≤ C * (M * (‖y-x‖ + ‖R‖ * t) * t) :=
  (hcoercive _).trans (mul_le_mul_of_nonneg_left
    (frozen_mean_error_local hV ho hb hR hD hA hM ht hi he) hC)

end Crossing.Contact
end
