module

public import Frontier.TubeMoll

@[expose] public section

/-! Quadratic tilt of a smooth level function, with the full trace and radial variations. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {W : Model.X n → Model.X n} {f : Model.X n → ℝ} {h : ℝ}

def levelTilt (f : Model.X n → ℝ) (h : ℝ) (x : Model.X n) : ℝ :=
  f x + (h/2) * ‖x‖ ^ 2

theorem levelTilt_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ ∞ (levelTilt f h) :=
  hf.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))

theorem levelTilt_gradient (hf : Differentiable ℝ f) (h : ℝ) :
    gradient (levelTilt f h) = fun y => gradient f y + h • y := by
  funext y
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt,map_add]
  have eq : (h/2) • (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ (Model.X n))) =
      InnerProductSpace.toDual ℝ (Model.X n) (h • y) := by
    ext v
    simp [two_smul]
    ring
  rw [← eq]
  exact (hf y).hasGradientAt.hasFDerivAt.add
    ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_smul (h/2))

theorem tilt_field_deriv (hd : DifferentiableAt ℝ W x) (h : ℝ) :
    HasFDerivAt (fun y => W y + h • y)
      (fderiv ℝ W x + h • ContinuousLinearMap.id ℝ (Model.X n)) x :=
  hd.hasFDerivAt.add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul h)

theorem tilt_field_div (hd : DifferentiableAt ℝ W x) (h : ℝ) :
    Model.divField (fun y => W y + h • y) x = Model.divField W x + n*h := by
  unfold Model.divField
  rw [(tilt_field_deriv hd h).fderiv]
  simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib]

theorem tilt_field_radial (hd : DifferentiableAt ℝ W x) (h : ℝ) (hu : ‖u‖ = 1) :
    inner ℝ u (fderiv ℝ (fun y => W y + h • y) x u) =
      inner ℝ u (fderiv ℝ W x u) + h := by
  rw [(tilt_field_deriv hd h).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

end Crossing.Contact
end
