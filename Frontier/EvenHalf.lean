import Frontier.HalfTest

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

theorem unit_normal_ae_ne_zero (hw : ‖w‖ = 1) :
    ∀ᵐ z ∂volume, inner ℝ w z ≠ 0 := by
  let S := LinearMap.ker (innerSL ℝ w).toLinearMap
  have h : S ≠ ⊤ := by
    intro hs
    have hm : w ∈ S := by rw [hs]; exact Submodule.mem_top
    change inner ℝ w w = 0 at hm
    rw [real_inner_self_eq_norm_sq,hw] at hm
    norm_num at hm
  have hz := Measure.addHaar_submodule volume S h
  filter_upwards [ae_iff.mpr (show volume {z | ¬ (z ∉ S)} = 0 by simpa using hz)] with z hz
  exact hz

theorem even_kernel_half (hw : ‖w‖ = 1) (hi : Integrable k volume)
    (he : ∀ z, k (-z) = k z) (hm : ∫ z, k z = 1) :
    (∫ z in {z | inner ℝ w z < 0}, k z) = 1/2 := by
  let H := {z | inner ℝ w z < 0}
  have hH : MeasurableSet H :=
    (isOpen_lt (by fun_prop : Continuous fun z => inner ℝ w z) continuous_const).measurableSet
  have hneg : (∫ z in Hᶜ, k z) = ∫ z in H, k z := by
    rw [← integral_indicator hH.compl,← integral_indicator hH,
      ← integral_neg_eq_self (H.indicator k) volume]
    apply integral_congr_ae
    filter_upwards [unit_normal_ae_ne_zero hw] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [Set.indicator,H,h,inner_neg_right,show ¬ 0 < inner ℝ w z from not_lt.mpr h.le]
    · simp [Set.indicator,H,h,inner_neg_right,he,show ¬ inner ℝ w z < 0 from not_lt.mpr h.le]
  have ht := integral_add_compl hH hi
  rw [hneg,hm] at ht
  change (∫ z in H, k z) = 1/2
  linarith

theorem kernel_strip_limit (hw : ‖w‖ = 1) (hi : Integrable k volume) :
    Tendsto (fun d : ℝ => ∫ z in {z | |inner ℝ w z| < d}, k z)
      (𝓝[>] 0) (𝓝 0) := by
  have hS (d : ℝ) : MeasurableSet {z | |inner ℝ w z| < d} :=
    (isOpen_lt (by fun_prop : Continuous fun z => |inner ℝ w z|) continuous_const).measurableSet
  simp_rw [← integral_indicator (hS _)]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Model.X n))) (l := 𝓝[>] (0:ℝ))
    (F := fun d => {z | |inner ℝ w z| < d}.indicator k) (f := fun _ => (0:ℝ))
    (fun z => ‖k z‖) (Eventually.of_forall fun d => (hi.indicator (hS d)).aestronglyMeasurable)
    (Eventually.of_forall fun d => ae_of_all _ fun z => by
      by_cases hz : |inner ℝ w z| < d <;> simp [Set.indicator,hz]) hi.norm (by
      filter_upwards [unit_normal_ae_ne_zero hw] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(eventually_lt_nhds (abs_pos.mpr hz)).filter_mono nhdsWithin_le_nhds] with d hd
      exact (Set.indicator_of_notMem (show z ∉ {z | |inner ℝ w z| < d} from not_lt.mpr hd.le) k).symm)
  simpa using ht

end Crossing.Contact
end
