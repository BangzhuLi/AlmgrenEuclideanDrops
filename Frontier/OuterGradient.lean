module

public import Frontier.SmoothGradient
public import Frontier.LayerClip

@[expose] public section

/-! A convex gradient field with a nondecreasing amplitude has
nonnegative divergence, quantitatively on the rising part. -/
open Set MeasureTheory LiMath.Analysis
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {F : Model.X n → ℝ} {w : ℝ → ℝ}

theorem convex_flux_trace (hf : ContDiff ℝ 2 F) (hc : ConvexOn ℝ univ F)
    (hw : ContDiff ℝ 1 w) (x : Model.X n) (hp : 0 ≤ w (F x)) :
    deriv w (F x) * ‖gradient F x‖^2 ≤
      traceDiv (fun y => w (F y) • gradient F y) x := by
  have htr : 0 ≤ traceDiv (gradient F) x := by
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    rw [traceDiv,LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      e.coe_toBasis, e.coe_toBasis_repr_apply, e.repr_apply_apply]
    exact Finset.sum_nonneg fun i _ => (smooth_gradient_psd hf hc x).2 (e i)
  have hfg := ((hw.differentiable one_ne_zero (F x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiable (by decide) x).hasFDerivAt)
  change _ ≤ traceDiv (fun y => (w ∘ F) y • gradient F y) x
  rw [layer_trace_product (f := w ∘ F) hfg.differentiableAt
    ((smooth_gradient_C1 hf).differentiable one_ne_zero x),hfg.fderiv]
  have he : fderiv ℝ F x (gradient F x) = ‖gradient F x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_gradient_left]
  rw [smul_apply,smul_eq_mul,he]
  exact le_add_of_nonneg_left (mul_nonneg hp htr)

end Crossing.Contact
end
