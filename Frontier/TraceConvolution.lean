import Frontier.PotentialMoll
import Frontier.Model
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Volume normalization and the divergence of a vector convolution.
The derivative falls on a compact C¹ kernel only. -/
open Set MeasureTheory Filter Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology Convolution
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {r : ℝ}
  {k : Model.X n → ℝ} {F : Model.X n → Model.X n}

theorem moll_volume_rescaled (k : Model.X n → ℝ) (F : Model.X n → Model.X n)
    (hr : 0 < r) (y : Model.X n) :
    moll volume k F r y = ∫ x, (k (r⁻¹ • (y-x)) / r^n) • F x := by
  let G := fun z => k (r⁻¹ • z) • F (y-z)
  have h := Measure.integral_comp_smul_of_nonneg (hR := hr.le) volume G r
  have hdim : Module.finrank ℝ (Model.X n) = n := by simp [Model.X]
  rw [hdim,← integral_smul] at h
  simp only [G,inv_smul_smul₀ hr.ne'] at h
  rw [← integral_sub_left_eq_self (fun x => (k (r⁻¹ • (y-x)) / r^n) • F x) volume y]
  simp only [sub_sub_self,div_eq_inv_mul,mul_smul]
  exact h

theorem convolution_trace_derivative (hf : LocallyIntegrable F volume)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (y : Model.X n) :
    LinearMap.trace ℝ (Model.X n)
        (fderiv ℝ (fun z => ∫ x, k (z-x) • F x) y).toLinearMap =
      ∫ x, fderiv ℝ k (y-x) (F x) := by
  let X := Model.X n
  let L := (lsmul ℝ ℝ (E := X)).flip
  let D := fun x => (fderiv ℝ k (y-x)).smulRight (F x)
  have hd : HasFDerivAt (fun z => ∫ x, k (z-x) • F x) (∫ x, D x) y :=
    hc.hasFDerivAt_convolution_right L hf hk y
  have hi : Integrable D volume :=
    (hc.fderiv ℝ).convolutionExists_right (L.precompR X) hf
      (hk.continuous_fderiv one_ne_zero) y
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  rw [hd.fderiv]
  change tr (∫ x, D x) = _
  rw [← tr.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  change LinearMap.trace ℝ X ((fderiv ℝ k (y-x)).toLinearMap.smulRight (F x)) = _
  rw [LinearMap.trace_smulRight]
  rfl

end Crossing.Contact
end
