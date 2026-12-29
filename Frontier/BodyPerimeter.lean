module

public import Frontier.FluxFunctional
public import Frontier.PerimeterTest
public import Frontier.CapTransfer

@[expose] public section

/-! Compare the variational perimeter with a strictly outward field.
No differentiability of the boundary or representation of area is used. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory LiMath.Analysis
open scoped ENNReal

theorem traceDiv_integrable_body (hk : Model.body K) {W : Model.X n → Model.X n}
    (hw : ContDiff ℝ 1 W) : IntegrableOn (traceDiv W) K volume := by
  let X := Model.X n
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact (L.continuous.comp (hw.continuous_fderiv one_ne_zero)).continuousOn.integrableOn_compact hk.1

/-- A positive lower bound on all support components controls the full
perimeter, even for bodies with many supporting normals at a point. -/
theorem perimeter_le_of_outward (hk : Model.body K) {W : Model.X n → Model.X n}
    (hw : ContDiff ℝ 1 W) {a : ℝ} (ha : 0 < a)
    (hout : ∀ x v, Outer K x v → a < inner ℝ v (W x)) :
    Model.perimeter K ≤ ENNReal.ofReal ((∫ x in K, traceDiv W x) / a) := by
  unfold Model.perimeter Model.perimeterIn
  refine iSup_le fun Y => iSup_le fun hY => ENNReal.ofReal_le_ofReal ?_
  have hd := hY.1
  have hp : ∀ x v, Outer K x v → 0 < inner ℝ v ((W - a • Y) x) := by
    intro y v hy
    rw [Pi.sub_apply,Pi.smul_apply,inner_sub_right,real_inner_smul_right]
    have hu := real_inner_le_norm v (Y y)
    rw [hy.2.1,one_mul] at hu
    exact sub_pos.mpr ((mul_le_of_le_one_right ha.le (hu.trans (hY.2.2.2 y))).trans_lt
      (hout y v hy))
  have hsm : ContDiff ℝ 1 (a • Y) := hd.const_smul a
  have h := outward_flux (W := W - a • Y) (μ := volume) hk.1 hk.2.1 (hw.sub (hd.const_smul a)) hp
  have he : traceDiv (W - a • Y) = fun x => traceDiv W x - a * traceDiv Y x := by
    funext y
    unfold traceDiv
    rw [fderiv_sub (hw.differentiable one_ne_zero y)
      (hsm.differentiable one_ne_zero y),
      fderiv_const_smul (hd.differentiable one_ne_zero y),
      ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul,map_sub,
      map_smul,smul_eq_mul]
  rw [he,integral_sub (traceDiv_integrable_body hk hw)
    ((traceDiv_integrable_body hk hd).const_mul a),integral_const_mul] at h
  simp_rw [divField_eq_traceDiv]
  rw [le_div_iff₀ ha,mul_comm]
  exact sub_nonneg.mp h

theorem body_perimeter_lt_top (hk : Model.body K) : Model.perimeter K < ⊤ := by
  obtain ⟨c,hc⟩ := hk.2.2
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let W : Model.X n → Model.X n := fun y => y - c
  have hw : ContDiff ℝ 1 W := contDiff_id.sub contDiff_const
  refine lt_of_le_of_lt (perimeter_le_of_outward hk hw (show 0 < s/4 by positivity) ?_)
    ENNReal.ofReal_lt_top
  intro y v hy
  have hb : c + (s/2) • v ∈ K := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hy.2.1,mul_one,
      abs_of_pos (half_pos hs)]
    exact half_lt_self hs
  have hl := hy.2.2 _ hb
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hy.2.1] at hl
  unfold W
  rw [inner_sub_right]
  linarith only [hl,hs]


end Crossing.Contact
end
