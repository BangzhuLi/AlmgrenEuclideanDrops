import Frontier.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Relative derivatives on a measurable set agree almost everywhere.
A rank-one correction to the identity would otherwise have zero determinant
on the disagreement set, contrary to the area formula for the identity. -/
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Send one nonzero vector in the image of A back to its preimage.
No measurability of the choice of correction is needed. -/
private theorem singular_correction (A : X →L[ℝ] X) :
    ∃ B : X →L[ℝ] X, A ≠ 0 → (ContinuousLinearMap.id ℝ X - B.comp A).det = 0 := by
  by_cases h : A = 0
  · exact ⟨0,fun hn => (hn h).elim⟩
  obtain ⟨v,hv⟩ : ∃ v : X, A v ≠ 0 := by
    by_contra! hz
    exact h (ContinuousLinearMap.ext hz)
  have nv : v ≠ 0 := fun hv' => hv (by rw [hv',map_zero])
  let B := (innerSL ℝ (A v)).smulRight ((‖A v‖ ^ 2)⁻¹ • v)
  have he : (ContinuousLinearMap.id ℝ X - B.comp A) v = 0 := by
    change v - (inner ℝ (A v) (A v)) • ((‖A v‖ ^ 2)⁻¹ • v) = 0
    rw [real_inner_self_eq_norm_sq, smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)),
      sub_self]
  refine ⟨B,fun _ => ?_⟩
  let M := (ContinuousLinearMap.id ℝ X - B.comp A).toLinearMap
  change M.det = 0
  by_contra hn
  have hu : IsUnit M := (LinearMap.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hn)
  let N : Module.End ℝ X := ↑(hu.unit⁻¹)
  have hN : N * M = 1 := hu.unit.inv_val
  apply nv
  have hz : (N * M) v = 0 := by
    change N (M v) = 0
    have hm : M v = 0 := he
    rw [hm,map_zero]
  rw [hN] at hz
  exact hz

variable [MeasurableSpace X] [BorelSpace X]

/-- No interior or convexity is required. Both fields are only specified
on S. The area theorem for the identity supplies the null exceptional set. -/
theorem ae_equal_relative_derivatives {S : Set X} {f : X → X}
    {F G : X → X →L[ℝ] X} (μ : Measure X) [μ.IsAddHaarMeasure] (hs : MeasurableSet S)
    (hF : ∀ x ∈ S, HasFDerivWithinAt f (F x) S x)
    (hG : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ∀ᵐ x ∂μ.restrict S, F x = G x := by
  choose B hB using fun x => singular_correction (F x - G x)
  let M := fun x => ContinuousLinearMap.id ℝ X - (B x).comp (F x - G x)
  have hd (x) (hx : x ∈ S) : HasFDerivWithinAt id (M x) S x := by
    have hzero : HasFDerivWithinAt (fun _ => (0 : X)) (F x - G x) S x := by
      have h := (hF x hx).sub (hG x hx)
      rw [sub_self] at h
      exact h
    have hcomp := (B x).hasFDerivAt.comp_hasFDerivWithinAt x hzero
    have hh := (hasFDerivWithinAt_id (𝕜 := ℝ) x S).sub hcomp
    change HasFDerivWithinAt (fun y => y - (B x) 0) (M x) S x at hh
    change HasFDerivWithinAt (fun y => y) (M x) S x
    simpa only [map_zero,sub_zero] using hh
  have ht := abs_det_one (μ := μ) (Y := id) (E := S) hs (fun _ h => h)
    (fun _ _ _ _ h => h) hd Measure.map_id
  filter_upwards [ht] with x hx
  by_contra hn
  have hz : (M x).det = 0 := hB x (sub_ne_zero.mpr hn)
  rw [hz,abs_zero] at hx
  exact zero_ne_one hx

end Crossing.Jacobian
end
