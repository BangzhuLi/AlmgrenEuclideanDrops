module

public import Frontier.FrozenLocal
public import Frontier.KernelDerivative

@[expose] public section

/-! An affine approximation for smooth radial averages of Lipschitz fields.
The bound uses a single derivative of the kernel. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


def radialKernelCost (μ : Measure X) (b : X → ℝ) :=
  ∫ z, ‖fderiv ℝ b (-z)‖ ∂μ

omit [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem radialKernelCost_nonneg (μ : Measure X) (b : X → ℝ) :
    0 ≤ radialKernelCost μ b :=
  integral_nonneg (fun _ => norm_nonneg _)

def radialFlatMean (μ : Measure X) (b : X → ℝ) (V : X → X) (a : X) :=
  ∫ z, b z • V (a+z) ∂μ

private theorem radial_flat_deriv_zero (hb : RadialUnit μ b) (hV : Continuous V) :
    HasFDerivAt (radialFlatMean μ b V)
      (∫ z, (fderiv ℝ b (-z)).smulRight (V z) ∂μ) 0 := by
  have he : radialFlatMean μ b V = fun y : X => ∫ z, b (y-z) • V z ∂μ := by
    funext y
    rw [← integral_add_left_eq_self (μ := μ) (fun z => b (y-z) • V z) y]
    simp only [show ∀ z, y-(y+z) = -z by intro z; abel,hb.even,radialFlatMean]
  rw [he]
  exact kernel_deriv hV (hb.smooth.of_le (by simp)) hb.support

private theorem radial_flat_differentiable (hb : RadialUnit μ b) (hV : Continuous V) (y : X) :
    DifferentiableAt ℝ (radialFlatMean μ b V) y := by
  let F := fun z => V (y+z)
  have he : radialFlatMean μ b V = radialFlatMean μ b F ∘ (fun z => z-y) := by
    funext x
    simp only [Function.comp_apply,radialFlatMean,F,← add_assoc,
      show y+(x-y) = x by abel]
  have h := (radial_flat_deriv_zero hb (V := F)
      (hV.comp (continuous_const.add continuous_id))).differentiableAt
  rw [he]
  exact (show DifferentiableAt ℝ (radialFlatMean μ b F) (y-y) by simpa only [sub_self] using h).comp y (f := fun z => z-y)
    ((differentiableAt_id (𝕜 := ℝ) (x := y)).sub_const y)

theorem radial_flat_deriv_bound (hb : RadialUnit μ b) (hV : LipschitzWith L V) (y : X) :
    ‖fderiv ℝ (radialFlatMean μ b V) y - fderiv ℝ (radialFlatMean μ b V) 0‖ ≤
      radialKernelCost μ b * ((L:ℝ) * ‖y‖) := by
  let F := fun z => V (y+z) - V z
  let J := radialFlatMean μ b V
  have hF : Continuous F := (hV.continuous.comp (continuous_const.add continuous_id)).sub
    hV.continuous
  have hi (v : X) : Integrable (fun z => b z • V (v+z)) μ :=
    (hb.smooth.continuous.smul (hV.continuous.comp
      (continuous_const.add continuous_id))).integrable_of_hasCompactSupport hb.compact.smul_right
  have he : radialFlatMean μ b F = fun z => J (y+z) - J z := by
    funext z
    simp only [J,radialFlatMean,F,smul_sub,← add_assoc,integral_sub (hi (y+z)) (hi z)]
  have hd : HasFDerivAt (radialFlatMean μ b F) (fderiv ℝ J y - fderiv ℝ J 0) 0 := by
    rw [he]
    have hy : HasFDerivAt J (fderiv ℝ J y) (y+0) := by
      rw [add_zero]
      exact (radial_flat_differentiable hb hV.continuous y).hasFDerivAt
    refine HasFDerivAt.sub ?_ (radial_flat_differentiable hb hV.continuous 0).hasFDerivAt
    simpa [Function.comp_def] using hy.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0:X)).const_add y)
  change ‖fderiv ℝ J y - fderiv ℝ J 0‖ ≤ _
  have hi' : Integrable (fun z => ‖fderiv ℝ b (-z)‖) μ :=
    ((hb.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (μ := μ) (hb.compact.fderiv ℝ)).comp_neg.norm
  rw [hd.unique (radial_flat_deriv_zero hb hF),radialKernelCost,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi'.mul_const _)
  refine Eventually.of_forall fun z => ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_left
    (show ‖F z‖ ≤ _ by simpa only [add_sub_cancel_right] using hV.norm_sub_le (y+z) z)
    (norm_nonneg _)

theorem radial_flat_taylor (hb : RadialUnit μ b) (hV : LipschitzWith L V) (w : X) :
    let J := radialFlatMean μ b V
    ‖J w - J 0 - fderiv ℝ J 0 w‖ ≤ radialKernelCost μ b * (L:ℝ) * ‖w‖ ^ 2 := by
  intro J
  have hd (x : X) (_hx : x ∈ closedBall (0:X) ‖w‖) : DifferentiableAt ℝ J x :=
    radial_flat_differentiable hb hV.continuous x
  have he (x : X) (hx : x ∈ closedBall (0:X) ‖w‖) :
      ‖fderiv ℝ J x - fderiv ℝ J 0‖ ≤ radialKernelCost μ b * ((L:ℝ) * ‖w‖) :=
    (radial_flat_deriv_bound hb hV x).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hx) L.coe_nonneg) (radialKernelCost_nonneg μ b))
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le' hd he
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr (le_refl ‖w‖))
  simpa only [sub_zero,sq,mul_assoc] using h

end Crossing.Contact
end
