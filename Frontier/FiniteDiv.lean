import Frontier.FiniteInverse
import Frontier.FiniteFlux

/-! Integrability on unbounded sets needs only a lower divergence
bound. No global Hessian bound or absolute integrability is assumed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {V : Model.X n → Model.X n} {b : ℝ}

theorem integrable_div_of_lower_bound (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ 1)
    (h₀ : 0 ≤ b) (hl : ∀ y, -b ≤ traceDiv V y) :
    IntegrableOn (traceDiv V) E := by
  let η := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by unfold η; positivity
  choose R hrad hR hr hpos hdiff using fun j : ℕ =>
    exists_small_ball_shell hn he.1 (lt_top_iff_ne_top.mpr hv) (hη j) (j:ℝ) 0
  let A := fun j => E ∩ closedBall (0 : Model.X n) (R j)
  have hA j : A j ⊆ E := inter_subset_left
  have hc j := (ballCut (q := 0) he (hr j) (hη j).le
    ⟨hrad j,hpos j,hdiff j⟩).1
  have hm (j) : MeasurableSet (A j) := (hc j).1.1
  let H := fun y => traceDiv V y + b
  have hnH (y) : 0 ≤ H y := by unfold H; linarith only [hl y]
  have h' (j) : IntegrableOn (traceDiv V) (A j) :=
    ((traceDiv_continuous_C1 hV).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Model.X n) (R j))).mono_set inter_subset_right
  have hcon : IntegrableOn (fun _ => b) E := integrableOn_const hv
  let c := fun j => (Model.perimeter E).toReal + 5 * η j + volume.real E * b
  have hlim : Tendsto c atTop (𝓝 ((Model.perimeter E).toReal + volume.real E * b)) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5:ℝ)).const_add
        (Model.perimeter E).toReal).add_const (volume.real E*b)
  have hi : IntegrableOn H E := by
    refine (integral_limit_le_of_nonneg_tendsto (F := fun j => (A j).indicator H)
      ?_ ?_ ?_ hlim ?_).1
    · intro j
      rw [integrable_indicator_iff (hm j), IntegrableOn, restrict_restrict_of_subset (hA j)]
      exact (h' j).add (hcon.mono_set (hA j))
    · intro j
      exact Eventually.of_forall fun y => indicator_nonneg (fun y _ => hnH y) y
    · intro j
      rw [integral_indicator (hm j),restrict_restrict_of_subset (hA j)]
      unfold H c
      rw [integral_add (h' j) (hcon.mono_set (hA j)),setIntegral_const,smul_eq_mul]
      have ht := integral_traceDiv_le_scaled (E := A j)
        (isBounded_closedBall.subset inter_subset_right) (hc j).1 hV zero_lt_one hb
      rw [one_mul] at ht
      exact add_le_add (ht.trans (hc j).2)
        (mul_le_mul_of_nonneg_right (measureReal_mono (hA j) hv) h₀)
    · filter_upwards [ae_restrict_mem he.1] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with j hj
      have h : y ∈ A j := ⟨hy,mem_closedBall_zero_iff.mpr (hj.trans (hR j).le)⟩
      exact (indicator_of_mem h H).symm
  simpa only [H,Pi.sub_def,add_sub_cancel_right] using hi.sub hcon

end Crossing.Contact
end
