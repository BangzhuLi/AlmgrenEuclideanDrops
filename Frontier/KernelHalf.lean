import Frontier.LocalKernel
import Frontier.EvenHalf

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

theorem localKernel_tangent (hr : 0 < r) (hw : ‖w‖ = 1) (hi : Integrable k volume)
    (he : ∀ z, k (-z) = k z) (hm : ∫ z, k z = 1) (x : Model.X n) :
    (∫ y in {y | inner ℝ w (y-x) < 0}, localKernel k x r y) = 1/2 := by
  let H := {y | inner ℝ w (y-x) < 0}
  have hH : MeasurableSet H := (isOpen_lt (by fun_prop :
    Continuous fun y => inner ℝ w (y-x)) continuous_const).measurableSet
  have hG : MeasurableSet {y | inner ℝ w y < 0} :=
    (isOpen_lt (by fun_prop : Continuous fun y => inner ℝ w y) continuous_const).measurableSet
  rw [← even_kernel_half hw hi he hm,← integral_indicator hH,← integral_indicator hG]
  have h := localKernel_rescale (k := k) hr (H.indicator (fun _ => (1:ℝ))) x
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae <| ae_of_all _ fun z => by by_cases hz : z ∈ H <;> simp [Set.indicator,hz]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hu : x + r • z ∈ H ↔ inner ℝ w z < 0 := by
    simp only [H,mem_ofPred_eq,add_sub_cancel_left,real_inner_smul_right]
    conv_lhs => rhs; rw [← mul_zero r]
    exact mul_lt_mul_iff_right₀ hr
  by_cases hz : inner ℝ w z < 0 <;> simp [Set.indicator,hu,hz]

theorem localKernel_strip (hr : 0 < r) (x w : Model.X n) (d : ℝ) :
    (∫ y in {y | |inner ℝ w (y-x)| < d*r}, localKernel k x r y) =
      ∫ z in {z | |inner ℝ w z| < d}, k z := by
  let H := {y | |inner ℝ w (y-x)| < d*r}
  have hH : MeasurableSet H := (isOpen_lt (by fun_prop :
    Continuous fun y => |inner ℝ w (y-x)|) continuous_const).measurableSet
  have hG : MeasurableSet {y | |inner ℝ w y| < d} :=
    (isOpen_lt (by fun_prop : Continuous fun y => |inner ℝ w y|) continuous_const).measurableSet
  rw [← integral_indicator hH,← integral_indicator hG]
  have h := localKernel_rescale (k := k) hr (H.indicator (fun _ => (1:ℝ))) x
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae <| ae_of_all _ fun z => by by_cases hz : z ∈ H <;> simp [Set.indicator,hz]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hu : x + r • z ∈ H ↔ |inner ℝ w z| < d := by
    simp only [H,mem_ofPred_eq,add_sub_cancel_left,real_inner_smul_right,abs_mul,abs_of_pos hr]
    rw [mul_comm d,mul_lt_mul_iff_right₀ hr]
  by_cases hz : |inner ℝ w z| < d <;> simp [Set.indicator,hu,hz]

end Crossing.Contact
end
