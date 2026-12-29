module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Columnwise cancellation for DZ - div(Z) I and its scalar shift.
The product always acts on ξ by DZ itself, with no adjoint. -/

open Filter
open scoped Topology
noncomputable section
namespace LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {Z ξ : X → X} {f g : X → ℝ} {x : X}

/-- Divergence as the ordinary trace of the real Fréchet derivative. -/
def traceDiv (Z : X → X) (x : X) : ℝ :=
  LinearMap.trace ℝ X (fderiv ℝ Z x).toLinearMap

/-- The shifted stress tensor acting on a vector on the right. -/
def stressTensor (Z : X → X) (f : X → ℝ) (a : ℝ) (x : X) : Module.End ℝ X :=
  (fderiv ℝ Z x).toLinearMap + (f x - traceDiv Z x + a) • 1

private def trOperator (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : (X →L[ℝ] X) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)

/-- Full product derivative for use before taking the trace. -/
theorem hasFDerivAt_stress (a : ℝ)
    (hZZ : DifferentiableAt ℝ (fderiv ℝ Z) x)
    (hξ : DifferentiableAt ℝ ξ x) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y => stressTensor Z f a y (ξ y))
      ((fderiv ℝ Z x).comp (fderiv ℝ ξ x) +
        (fderiv ℝ (fderiv ℝ Z) x).flip (ξ x) +
        ((f x - traceDiv Z x + a) • fderiv ℝ ξ x +
          (fderiv ℝ f x - fderiv ℝ (traceDiv Z) x).smulRight (ξ x))) x := by
  have hd : DifferentiableAt ℝ (traceDiv Z) x :=
    ((trOperator X).hasFDerivAt.comp x hZZ.hasFDerivAt).differentiableAt
  exact (hZZ.hasFDerivAt.clm_apply hξ.hasFDerivAt).fun_add
    (((hf.hasFDerivAt.fun_sub hd.hasFDerivAt).add_const a).fun_smul hξ.hasFDerivAt)

/-- The pointwise stress identity needs the first derivative of Z on
a neighborhood and its derivative only at the point in question. -/
theorem traceDiv_stress (a : ℝ)
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hZZ : DifferentiableAt ℝ (fderiv ℝ Z) x)
    (hξ : DifferentiableAt ℝ ξ x) (hf : DifferentiableAt ℝ f x) :
    traceDiv (fun y => stressTensor Z f a y (ξ y)) x =
      LinearMap.trace ℝ X (stressTensor Z f a x * (fderiv ℝ ξ x).toLinearMap) +
      inner ℝ (gradient f x) (ξ x) := by
  let H := fderiv ℝ (fderiv ℝ Z) x
  let d := (trOperator X).comp H
  have hd : HasFDerivAt (traceDiv Z) d x :=
    (trOperator X).hasFDerivAt.comp x hZZ.hasFDerivAt
  have hsym : H.flip (ξ x) = H (ξ x) := by
    apply ContinuousLinearMap.ext
    intro u
    exact second_derivative_symmetric_of_eventually
      (hZ.mono fun _ h => h.hasFDerivAt) hZZ.hasFDerivAt u (ξ x)
  have htr : (fderiv ℝ f x - d).toLinearMap (ξ x) =
      fderiv ℝ f x (ξ x) - LinearMap.trace ℝ X (H (ξ x)).toLinearMap := rfl
  rw [inner_gradient_left]
  rw [traceDiv, (hasFDerivAt_stress a hZZ hξ hf).fderiv, hd.fderiv]
  change LinearMap.trace ℝ X
    ((fderiv ℝ Z x).toLinearMap * (fderiv ℝ ξ x).toLinearMap +
     (H.flip (ξ x)).toLinearMap +
     ((f x - traceDiv Z x + a) • (fderiv ℝ ξ x).toLinearMap +
       (fderiv ℝ f x - d).toLinearMap.smulRight (ξ x))) = _
  rw [hsym, stressTensor, add_mul, smul_mul_assoc, one_mul]
  simp only [map_add, LinearMap.trace_smulRight, htr]
  abel

/-- Every column of the unshifted corrected derivative has zero divergence. -/
theorem traceDiv_columns (p : X)
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hZZ : DifferentiableAt ℝ (fderiv ℝ Z) x) :
    traceDiv (fun y => fderiv ℝ Z y p - traceDiv Z y • p) x = 0 := by
  have h := traceDiv_stress 0 hZ hZZ
    (differentiableAt_const (c := p)) (differentiableAt_const (c := (0:ℝ)))
  rw [inner_gradient_left, (hasFDerivAt_const (𝕜 := ℝ) p x).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).fderiv] at h
  simpa only [stressTensor, zero_add, add_zero, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply, neg_smul, sub_eq_add_neg,
    ContinuousLinearMap.toLinearMap_zero, mul_zero, map_zero, zero_apply] using! h

/-- For f = λ - g the scalar derivative enters with a minus sign. -/
theorem traceDiv_stress_sub (a l : ℝ)
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hZZ : DifferentiableAt ℝ (fderiv ℝ Z) x)
    (hξ : DifferentiableAt ℝ ξ x) (hg : DifferentiableAt ℝ g x) :
    traceDiv (fun y => stressTensor Z (fun z => l - g z) a y (ξ y)) x =
      LinearMap.trace ℝ X
        (stressTensor Z (fun z => l - g z) a x * (fderiv ℝ ξ x).toLinearMap) -
      inner ℝ (gradient g x) (ξ x) := by
  rw [traceDiv_stress a hZ hZZ hξ (hg.const_sub l), inner_gradient_left,
    inner_gradient_left, fderiv_const_sub, neg_apply, sub_eq_add_neg]

end LiMath.Analysis
end
