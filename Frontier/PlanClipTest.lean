import Frontier.PlanClamp

/-! Continuous bounded tests from a frozen smooth potential. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {b : Model.X n → ℝ} {C : ℝ}

def planClipTest (hb : ContDiff ℝ 2 b) (hC : 0 ≤ C) :
    BoundedContinuousFunction (Model.X n × Model.X n) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => planClip C (Model.linearCost b z))
    (continuous_const.max
      ((((smooth_gradient_C1 hb).continuous.comp continuous_fst).inner
        (continuous_snd.sub continuous_fst)).min continuous_const))
    C (fun z => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hC) (min_le_right _ _)⟩)

theorem planClipTest_integrable (hb : ContDiff ℝ 2 b) (hC : 0 ≤ C)
    (π : FiniteMeasure (Model.X n × Model.X n)) :
    Integrable (fun z => planClip C (Model.linearCost b z)) π.toMeasure := by
  let u := planClipTest hb hC
  exact (integrable_const ‖u‖).mono' u.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => u.norm_coe_le_norm z)

end Crossing.Contact
end
