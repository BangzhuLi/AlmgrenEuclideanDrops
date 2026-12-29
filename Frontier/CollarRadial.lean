module

public import Frontier.CollarStationary

@[expose] public section

/-! The radial part of the singular metric yields a strictly positive
contribution of order one near the boundary. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem collarTrace_radial (z : Model.X n) (Q : Model.X n →L[ℝ] Model.X n) :
    collarTrace z Q =
      2 * reciprocalW z ^ 3 * inner ℝ (normal z) (Q (normal z)) -
      reciprocalW z ^ 2 * inverseCost z Q := by
  let l := (innerSL ℝ (normal z)).toLinearMap.comp Q.toLinearMap
  have hj : (fderiv ℝ normal z).toLinearMap * Q.toLinearMap =
      reciprocalW z • (Q.toLinearMap - l.smulRight (normal z)) := by
    rw [(normal_deriv z).fderiv]
    rfl
  have hd : l (normal z) = inner ℝ (normal z) (Q (normal z)) := rfl
  rw [collarTrace,inverseCost,hj,map_smul,map_sub,LinearMap.trace_smulRight,hd,smul_eq_mul]
  ring

theorem collar_slope_pos (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hδ : 0 < δ) (hx : x ∈ interior K) (hdu : DifferentiableAt ℝ u x)
    (v : Model.X n) :
    let p := slope (envelope K) u δ
    ‖v‖^2 + inner ℝ (p x) v ^ 2 ≤
      height (envelope K) δ x * inner ℝ v (fderiv ℝ p x v) := by
  intro p
  have hsp : ∀ᶠ y in 𝓝 x, height (envelope K) δ y • p y = y + u y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact smul_inv_smul₀ (envelope_height_positive hk hδ hy).ne' _
  have he := derivative_slope hsp (envelope_slope_gradient hk hu hl hδ hx)
    (envelope_slope_differentiable hk hu hl hδ hx hdu) hdu v
  have hd := slope_deriv_nonneg hu hx hdu.hasFDerivAt.hasFDerivWithinAt v
  rw [real_inner_comm (fderiv ℝ p x v) v,← real_inner_smul_left,he,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_smul_left]
  linarith only [hd]

theorem collar_radial_lower {s : ℝ} (hs : 0 < s) (hM : s * W z ≤ M)
    (hQ : ‖z‖^2 + inner ℝ z z ^ 2 ≤ s * inner ℝ z (Q z)) :
    ‖normal z‖^2 ≤ M * reciprocalW z ^ 3 * inner ℝ (normal z) (Q (normal z)) := by
  rw [real_inner_self_eq_norm_sq] at hQ
  have hw := W_pos z
  have hl : 0 ≤ inner ℝ z (Q z) := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ ‖z‖^2 + (‖z‖^2)^2).trans hQ) hs
  rw [normal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
    map_smul,real_inner_smul_left,real_inner_smul_right,reciprocalW]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity))
  field_simp
  nlinarith only [hQ,congrArg (fun t => t * ‖z‖ ^ 2) (W_sq z)]

end Crossing.Contact
end
