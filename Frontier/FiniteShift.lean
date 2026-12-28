import Frontier.SelectedLimit
import Frontier.TruncatedMinimum

/-! A positive weak-limit test for translations of finite couplings. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {X V : Type*} [NormedAddCommGroup V] {F : X → V}

def shiftGain (F : X → V) (t : V) (x : X) : ℝ :=
  1 - min 1 (‖F x - t‖ ^ 2)

theorem shiftGain_nonneg (F : X → V) (t : V) (x : X) : 0 ≤ shiftGain F t x :=
  sub_nonneg.mpr (min_le_left _ _)

theorem shiftGain_bound (F : X → V) (t : V) (x : X) : ‖shiftGain F t x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (shiftGain_nonneg _ _ _)]
  exact sub_le_self _ (le_min zero_le_one (sq_nonneg _))

variable [TopologicalSpace X]

theorem shiftGain_cont (hF : Continuous F) (t : V) : Continuous (shiftGain F t) := by
  unfold shiftGain
  fun_prop

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem shiftGain_integrable (hF : Continuous F) (t : V) :
    Integrable (shiftGain F t) μ :=
  (integrable_const (1:ℝ)).mono' (shiftGain_cont hF t).aestronglyMeasurable
    (Eventually.of_forall (shiftGain_bound _ _))

theorem shiftGain_eq (hF : Continuous F) (t : V) :
    (∫ x, shiftGain F t x ∂μ) =
      μ.real univ - ∫ x, min 1 (‖F x - t‖ ^ 2) ∂μ := by
  have hc : Continuous (fun x => min 1 (‖F x - t‖ ^ 2)) := by fun_prop
  have hi : Integrable (fun x => min 1 (‖F x - t‖ ^ 2)) μ := by
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  unfold shiftGain
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul,mul_one]

theorem shiftGain_pos [SecondCountableTopology X] (hF : Continuous F) (hμ : μ ≠ 0) :
    ∃ t, 0 < ∫ x, shiftGain F t x ∂μ := by
  obtain ⟨x,hx⟩ := Measure.nonempty_support hμ
  let t := F x
  have hp : 0 < shiftGain F t x := by simp [shiftGain,t]
  refine ⟨t,lt_of_le_of_ne (integral_nonneg (shiftGain_nonneg _ _)) ?_⟩
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (shiftGain_nonneg F t)) (shiftGain_integrable hF t)).mp h.symm
  have hm := (Measure.mem_support_iff_forall _).mp hx {z | 0 < shiftGain F t z}
    ((shiftGain_cont hF t).continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
  apply hm.ne'
  exact measure_mono_null (fun _ hy => ne_of_gt hy) (ae_iff.mp hz)

theorem shiftGain_limit {ι : Type*} {l : Filter ι} {π : ι → FiniteMeasure X}
    {ν : FiniteMeasure X} (hF : Continuous F) (ht : Tendsto π l (𝓝 ν)) (t : V) :
    Tendsto (fun i => ∫ x, shiftGain F t x ∂(π i).toMeasure) l
      (𝓝 (∫ x, shiftGain F t x ∂ν.toMeasure)) := by
  let b := BoundedContinuousFunction.ofNormedAddCommGroup (shiftGain F t)
    (shiftGain_cont hF t) 1 (shiftGain_bound F t)
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction b).continuousAt.tendsto.comp ht

end Crossing.Contact.Alignment
end
