module

public import Frontier.TangentGraphEuler
public import Frontier.Normal

@[expose] public section

/-! The area factor splits off explicitly from a frozen graph operator.
No spectral theorem or regularity of the Hessian is used. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

def graphStretch (z : T) : T →L[ℝ] T :=
  ContinuousLinearMap.id ℝ T + (W z + 1)⁻¹ • (innerSL ℝ z).smulRight z

def graphFlatten (z : T) : T →L[ℝ] T :=
  ContinuousLinearMap.id ℝ T - (W z + 1)⁻¹ • (innerSL ℝ z).smulRight (normal z)

theorem graphStretch_apply (z x : T) :
    graphStretch z x = x + ((W z + 1)⁻¹ * inner ℝ z x) • z := by
  simp [graphStretch,smul_smul]

theorem graphFlatten_apply (z x : T) :
    graphFlatten z x = x - ((W z + 1)⁻¹ * inner ℝ z x) • normal z := by
  simp [graphFlatten,smul_smul]

theorem graphStretch_symm (z x y : T) :
    inner ℝ (graphStretch z x) y = inner ℝ x (graphStretch z y) := by
  rw [graphStretch_apply,graphStretch_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x z]
  ring

theorem graphFlatten_symm (z x y : T) :
    inner ℝ (graphFlatten z x) y = inner ℝ x (graphFlatten z y) := by
  rw [graphFlatten_apply,graphFlatten_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,normal,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x z]
  ring

private theorem graphStretch_inner (z x : T) :
    inner ℝ z (graphStretch z x) = W z * inner ℝ z x := by
  have hw := W_pos z
  have he : (W z + 1)⁻¹ * ‖z‖^2 = W z - 1 := by
    field_simp
    linarith only [W_sq z]
  rw [graphStretch_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [congrArg (fun t : ℝ => t * inner ℝ z x) he]

theorem graphFlatten_graphStretch (z x : T) :
    graphFlatten z (graphStretch z x) = x := by
  rw [graphFlatten_apply,graphStretch_inner,graphStretch_apply,normal,smul_smul]
  have hw := W_pos z
  rw [show (W z + 1)⁻¹ * (W z * inner ℝ z x) * (W z)⁻¹ =
    (W z + 1)⁻¹ * inner ℝ z x by field_simp,add_sub_cancel_right]

theorem graphStretch_graphFlatten (z x : T) :
    graphStretch z (graphFlatten z x) = x := by
  apply ext_inner_left ℝ
  intro y
  rw [← graphStretch_symm,← graphFlatten_symm,graphFlatten_graphStretch]

theorem graphStretch_sq (z x : T) :
    graphStretch z (graphStretch z x) = x + inner ℝ z x • z := by
  rw [graphStretch_apply,graphStretch_inner,graphStretch_apply,add_assoc,← add_smul]
  have hw := W_pos z
  rw [show (W z+1)⁻¹ * inner ℝ z x + (W z+1)⁻¹ * (W z * inner ℝ z x) =
    inner ℝ z x by field_simp; ring]

theorem graphFlatten_sq (z x : T) :
    graphFlatten z (graphFlatten z x) = Jacobian.bend z x := by
  have h := Jacobian.bend_inverse z (graphFlatten z (graphFlatten z x))
  rw [← graphStretch_sq,graphStretch_graphFlatten,graphStretch_graphFlatten] at h
  exact h.symm

def graphFrame (z : T) : T ≃L[ℝ] T where
  toLinearEquiv := { (graphFlatten z).toLinearMap with
    invFun := graphStretch z
    left_inv := graphStretch_graphFlatten z
    right_inv := graphFlatten_graphStretch z }
  continuous_toFun := (graphFlatten z).continuous
  continuous_invFun := (graphStretch z).continuous

theorem graphFrame_contract (z x : T) : ‖graphFrame z x‖ ≤ ‖x‖ := by
  change ‖graphFlatten z x‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← graphFlatten_symm,graphFlatten_sq,
    Jacobian.bend_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact sub_le_self _ (mul_self_nonneg _)

theorem graphFrame_inverse_bound (z x : T) :
    ‖(graphFrame z).symm x‖ ≤ W z * ‖x‖ := by
  change ‖graphStretch z x‖ ≤ W z * ‖x‖
  apply le_of_sq_le_sq _ (mul_nonneg (W_pos z).le (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,← graphStretch_symm,graphStretch_sq,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_pow,W_sq]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z x) 2
  rw [sq_abs,mul_pow] at hi
  linarith only [hi]

/-- Conjugation by the explicit symmetric square root of bend. -/
theorem graphFlatten_trace (z : T) (H : T →L[ℝ] T) :
    LinearMap.trace ℝ T (((graphFlatten z).comp H).comp (graphFlatten z)).toLinearMap =
      W z * LinearMap.trace ℝ T ((fderiv ℝ graphSlopeFlux z).comp H).toLinearMap := by
  let B := (graphFlatten z).toLinearMap
  have hb : B * B = (Jacobian.bend z).toLinearMap := LinearMap.ext (graphFlatten_sq z)
  have hd : ((fderiv ℝ graphSlopeFlux z).comp H).toLinearMap =
      (W z)⁻¹ • ((Jacobian.bend z).toLinearMap * H.toLinearMap) := by
    change ((fderiv ℝ normal z).comp H).toLinearMap = _
    rw [(normal_deriv z).fderiv]
    rfl
  change LinearMap.trace ℝ T (B * H.toLinearMap * B) = _
  rw [LinearMap.trace_mul_comm,← mul_assoc,hb,hd,map_smul,smul_eq_mul,
    mul_inv_cancel_left₀ (W_pos z).ne']


/-- Uniform bounds in the coordinates used by radial averaging. -/
theorem graphFlatten_data (z : T) (hz : 1 + ‖z‖^2 ≤ 4) :
    let R := graphFlatten z
    R.toLinearMap.IsSymmetric ∧ R.det ≠ 0 ∧ R.comp R = Jacobian.bend z ∧
      ‖R‖ ≤ 1 ∧ ∀ x, ‖x‖ ≤ 2 * ‖R x‖ := by
  intro R
  have hW : W z ≤ 2 := by nlinarith only [W_sq z,hz]
  refine ⟨fun x y => graphFlatten_symm z x y,?_,?_,?_,?_⟩
  · exact (graphFrame z).toLinearEquiv.isUnit_det'.ne_zero
  · ext x
    exact graphFlatten_sq z x
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact graphFrame_contract z x
  · intro x
    have h := graphFrame_inverse_bound z (graphFrame z x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

variable [FiniteDimensional ℝ T]

/-- Exact reduction to the scalar Laplacian in affine coordinates.
Only local first differentiability and the pointwise second derivative
at the point of evaluation are used. -/
theorem graphFrame_laplacian (z p y : T) (U : T → ℝ)
    (hu : ∀ᶠ w in 𝓝 (p + graphFrame z y), DifferentiableAt ℝ U w)
    (hh : DifferentiableAt ℝ (gradient U) (p + graphFrame z y)) :
    traceDiv (gradient (fun w => U (p + graphFrame z w))) y =
      W z * traceDiv (fderiv ℝ graphSlopeFlux z ∘ gradient U) (p + graphFrame z y) := by
  let B := graphFlatten z
  let F := fun w => p + B w
  have hf (w) : HasFDerivAt F B w := B.hasFDerivAt.const_add p
  have hh' : DifferentiableAt ℝ (gradient U) (F y) := hh
  have he : gradient (U ∘ F) =ᶠ[𝓝 y] (B ∘ (gradient U ∘ F)) := by
    have h : ∀ᶠ w in 𝓝 (F y), DifferentiableAt ℝ U w := hu
    filter_upwards [(hf y).continuousAt.eventually h] with w hw
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have eq : (InnerProductSpace.toDual ℝ T) (B (gradient U (F w))) =
        ((InnerProductSpace.toDual ℝ T) (gradient U (F w))).comp B := by
      ext v
      exact graphFlatten_symm z (gradient U (F w)) v
    simp only [Function.comp_apply,eq]
    exact hw.hasGradientAt.hasFDerivAt.comp w (hf w)
  have ht : HasFDerivAt (B ∘ (gradient U ∘ F))
      ((B.comp (fderiv ℝ (gradient U) (F y))).comp B) y :=
    B.hasFDerivAt.comp y (hh'.hasFDerivAt.comp y (hf y))
  change traceDiv (gradient (U ∘ F)) y =
    W z * traceDiv (fderiv ℝ graphSlopeFlux z ∘ gradient U) (F y)
  rw [traceDiv,he.fderiv_eq,ht.fderiv,traceDiv,
    fderiv_comp (F y) (fderiv ℝ graphSlopeFlux z).differentiableAt hh',
    (fderiv ℝ graphSlopeFlux z).fderiv]
  exact graphFlatten_trace z _

end Crossing.Contact
end
