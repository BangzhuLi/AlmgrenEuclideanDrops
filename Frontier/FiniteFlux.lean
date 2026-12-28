import Frontier.LayerFluxSmooth
import Frontier.BallSelection
import Frontier.BallCut

/-! The divergence pairing of a bounded field on a possibly unbounded
finite-volume target. No compact support or global derivative bound. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {V : Model.X n → Model.X n} {C : ℝ}

theorem integral_traceDiv_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hV : ContDiff ℝ 1 V) (hi : IntegrableOn (traceDiv V) E)
    (hC : 0 < C) (hb : ∀ x, ‖V x‖ ≤ C) :
    (∫ y in E, traceDiv V y) ≤ C * (Model.perimeter E).toReal := by
  let η := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by unfold η; positivity
  choose R h₀ hR hr hpos hdiff using fun j : ℕ =>
    exists_small_ball_shell hn he.1 (lt_top_iff_ne_top.mpr hv) (hη j) (j:ℝ) 0
  let A := fun j => E ∩ closedBall (0 : Model.X n) (R j)
  have hA j : A j ⊆ E := inter_subset_left
  have hc j := (ballCut (q := 0) he (hr j) (hη j).le
    ⟨h₀ j,hpos j,hdiff j⟩).1
  have hm (j) : MeasurableSet (A j) := (hc j).1.1
  let c := fun j => (Model.perimeter E).toReal + 5 * η j
  have hlim : Tendsto c atTop (𝓝 (Model.perimeter E).toReal) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5:ℝ)).const_add
        (Model.perimeter E).toReal
  have hl : Tendsto (fun j => ∫ y in E, (A j).indicator (traceDiv V) y)
      atTop (𝓝 (∫ y in E, traceDiv V y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖traceDiv V y‖)
      (fun j => hi.aestronglyMeasurable.indicator (hm j)) hi.norm ?_ ?_
    · intro j
      exact Eventually.of_forall fun y => by
        by_cases h : y ∈ A j
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h,norm_zero]
          exact norm_nonneg _
    filter_upwards [ae_restrict_mem he.1] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with j hj
    have h : y ∈ A j := ⟨hy,mem_closedBall_zero_iff.mpr (hj.trans (hR j).le)⟩
    exact (indicator_of_mem h (traceDiv V)).symm
  refine le_of_tendsto_of_tendsto hl (hlim.const_mul C) (Eventually.of_forall fun j => ?_)
  change (∫ y in E, (A j).indicator (traceDiv V) y) ≤ C * c j
  rw [integral_indicator (hm j), restrict_restrict_of_subset (hA j)]
  exact (integral_traceDiv_le_scaled (E := A j)
    (isBounded_closedBall.subset inter_subset_right) (hc j).1 hV hC hb).trans
    (mul_le_mul_of_nonneg_left (hc j).2 hC.le)

end Crossing.Contact
end
