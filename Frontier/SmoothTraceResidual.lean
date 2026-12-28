import Frontier.InverseTrace
import Frontier.SmoothGradient

/-! The scalar trace may be removed from the smooth nonnegative integrand
under the local gradient bound. No assumption concerning the density or
the singular component of a matrix-valued product is used. -/
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {U : Model.X n →L[ℝ] Model.X n} {p : Model.X n} {B : ℝ}
  {ζ u : Model.X n → ℝ}

theorem nonneg_trace_and_cost (hs : U.toLinearMap.IsSymmetric)
    (hu : ∀ z, 0 ≤ inner ℝ (U z) z) (p : Model.X n) :
    0 ≤ LinearMap.trace ℝ (Model.X n) U.toLinearMap ∧ 0 ≤ inverseCost p U := by
  have hId : ∀ z, 0 ≤ inner ℝ ((1 : Module.End ℝ (Model.X n)) z) z := by
    intro z
    change 0 ≤ inner ℝ z z
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have ht := Crossing.MetricOT.trace_test_nonneg _ U.toLinearMap hId hs hu
  rw [one_mul] at ht
  have h := trace_le_W_cube_inverseCost hs hu (le_refl ‖p‖)
  exact ⟨ht,nonneg_of_mul_nonneg_right (ht.trans h) (pow_pos (W_pos _) 3)⟩

theorem smooth_trace_residual (hu : ContDiff ℝ 2 u) (hc : ConvexOn ℝ univ u)
    (hζ : ∀ x, ζ x ∈ Icc (0:ℝ) 1) (hb : ∀ y ∈ tsupport ζ, ‖gradient u y‖ ≤ B)
    (x : Model.X n) :
    let q := gradient u
    let H := fderiv ℝ q x
    let D := ζ x * LinearMap.trace ℝ (Model.X n) H.toLinearMap
    0 ≤ D ∧ (W B ^ 3)⁻¹ * D ≤ inverseCost (q x) H := by
  intro q H D
  obtain ⟨hs,hp⟩ := smooth_gradient_psd hu hc x
  have ht : ∀ z, 0 ≤ inner ℝ (H z) z := fun z => by
    rw [real_inner_comm]
    exact hp z
  obtain ⟨htr,hcost⟩ := nonneg_trace_and_cost hs ht (q x)
  refine ⟨mul_nonneg (hζ x).1 htr,?_⟩
  by_cases hx : x ∈ tsupport ζ
  · apply (inv_mul_le_iff₀ (pow_pos (W_pos B) 3)).mpr
    exact (mul_le_of_le_one_left htr (hζ x).2).trans
      (trace_le_W_cube_inverseCost hs ht (hb x hx))
  · dsimp only [D]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]
    exact hcost

end Crossing.Contact
end
