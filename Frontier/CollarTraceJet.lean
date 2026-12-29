module

public import Frontier.CollarInverseJet
public import Frontier.LayerClip

@[expose] public section

/-! Closed formula for the regular divergence. The radial rank-one term
is evaluated before taking limits, along the Hessian supplied as input. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def collarTrace (z : Model.X n) (Q : Model.X n →L[ℝ] Model.X n) : ℝ :=
  (reciprocalW z)^3 * (3 * inner ℝ (normal z) (Q (normal z)) -
    LinearMap.trace ℝ (Model.X n) Q.toLinearMap)

theorem collarTrace_eq (hq : DifferentiableAt ℝ q y) :
    traceDiv (collarField ∘ q) y = collarTrace (q y) (fderiv ℝ q y) := by
  let l := ((innerSL ℝ (normal (q y))).toLinearMap.comp (fderiv ℝ q y).toLinearMap)
  have hd : (fderiv ℝ (collarField ∘ q) y).toLinearMap =
      (reciprocalW (q y))^3 •
        ((3 : ℝ) • l.smulRight (normal (q y)) - (fderiv ℝ q y).toLinearMap) := by
    rw [fderiv_comp y ((collarField_C1 n).differentiable one_ne_zero _) hq]
    apply LinearMap.ext
    intro e
    change fderiv ℝ collarField (q y) (fderiv ℝ q y e) =
      (reciprocalW (q y))^3 • ((3:ℝ) • (inner ℝ (normal (q y)) (fderiv ℝ q y e) •
      normal (q y)) - fderiv ℝ q y e)
    rw [collarField_deriv,smul_smul]
  rw [traceDiv,hd,map_smul,map_sub,map_smul,LinearMap.trace_smulRight]
  rfl

def collarDensity (g : Model.X n → ℝ) (y z x : Model.X n)
    (D Q : Model.X n →L[ℝ] Model.X n) : ℝ :=
  g (y - collarInverseValue z x) * collarTrace z Q +
    fderiv ℝ g (y - collarInverseValue z x)
      (collarField z - collarInverseD z x D (Q (collarField z)))

theorem collarDensity_eq (hg : ContDiff ℝ 1 g) (hS : ContDiff ℝ 1 S)
    (hq : ContDiff ℝ 1 q) (y : Model.X n) :
    traceDiv (fun v => g (v - collarInverseValue (q v) (S (q v))) • collarField (q v)) y =
      collarDensity g y (q y) (S (q y)) (fderiv ℝ S (q y)) (fderiv ℝ q y) := by
  let f := fun v => g (v - collarInverseValue (q v) (S (q v)))
  have hq' := hq.differentiable one_ne_zero y
  have hA := (collarInverse_deriv (hS.differentiable one_ne_zero (q y))).comp y hq'.hasFDerivAt
  have ht := (hasFDerivAt_id (𝕜 := ℝ) y).sub hA
  have hf := (hg.differentiable one_ne_zero (y - collarInverseValue (q y) (S (q y)))).hasFDerivAt.comp y
    (f := fun v => v - collarInverseValue (q v) (S (q v))) ht
  change HasFDerivAt f _ y at hf
  have hv := ((collarField_C1 n).comp hq).differentiable one_ne_zero y
  change traceDiv (fun v => f v • (collarField ∘ q) v) y = _
  rw [layer_trace_product (W := collarField ∘ q) hf.differentiableAt hv,
    collarTrace_eq hq',hf.fderiv]
  rfl

end Crossing.Contact
end
