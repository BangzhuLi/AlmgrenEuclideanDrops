import Frontier.GapIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! First-moment tail control for the common target. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

theorem plan_tail_integrable (hi : IntegrableOn id E) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun y => max (‖y‖-T) 0) E := by
  refine hi.norm.mono' ((continuous_norm.sub continuous_const).max
    continuous_const).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hT) (norm_nonneg _)

theorem plan_tail_limit (hi : IntegrableOn id E) :
    Tendsto (fun j : ℕ => ∫ y in E, max (‖y‖-(j:ℝ)) 0) atTop (𝓝 0) := by
  let F := fun (j : ℕ) (y : Model.X n) => max (‖y‖-(j:ℝ)) 0
  have hm : ∀ j, AEStronglyMeasurable (F j) (volume.restrict E) :=
    fun j => (plan_tail_integrable hi (Nat.cast_nonneg j)).aestronglyMeasurable
  have hd (j) : ∀ᵐ y ∂volume.restrict E, ‖F j y‖ ≤ ‖y‖ := by
    refine Eventually.of_forall fun y => ?_
    dsimp only [F]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg j)) (norm_nonneg _)
  have ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => F j y) atTop (𝓝 0) := by
    refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
    obtain ⟨m,hm'⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop m] with j hj
    exact (max_eq_right (sub_nonpos.mpr (hm'.le.trans (Nat.cast_le.mpr hj)))).symm
  simpa only [F,integral_zero] using
    (tendsto_integral_of_dominated_convergence (fun y => ‖y‖) hm hi.norm hd ht)

end Crossing.Contact
end
