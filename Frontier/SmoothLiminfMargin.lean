import Frontier.FiniteMargin
import Frontier.InverseCostBonus

/-! One upper bound for a family of smooth convex potentials, including
the precise test margin. No boundedness of E is needed. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem smooth_liminf_margin {u : ℕ → Model.X n → ℝ}
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hs : ∀ i, ContDiff ℝ 2 (u i)) (hc : ∀ i, ConvexOn ℝ univ (u i))
    (hV : IsOpen V) (hB : 0 ≤ B)
    (hb : ∀ᶠ i in atTop, ∀ x ∈ V, ‖gradient (u i) x‖ ≤ B) :
    liminf (fun i => ∫⁻ x in E, ENNReal.ofReal
      (inverseCost (gradient (u i) x) (fderiv ℝ (gradient (u i)) x))) atTop +
      ENNReal.ofReal (1 - B / W B) * perimeterMeasure E V ≤ Model.perimeter E := by
  let c := ENNReal.ofReal (1 - B / W B) * perimeterMeasure E V
  let A := fun i => ∫⁻ x in E, ENNReal.ofReal
    (inverseCost (gradient (u i) x) (fderiv ℝ (gradient (u i)) x))
  have h := nonnegative_liminf_add A (fun _ => c)
  rw [liminf_const] at h
  refine h.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [hb] with i hi
  refine smooth_inverse_margin_of_norm_le hn he hv (smooth_gradient_C1 (hs i)) ?_ hV hB hi
  refine Eventually.of_forall fun x => ?_
  obtain ⟨ht,hp⟩ := smooth_gradient_psd (hs i) (hc i) x
  exact (nonneg_trace_and_cost ht (fun z => by rw [real_inner_comm]; exact hp z) _).2

end Crossing.Contact
end
