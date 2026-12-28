import Frontier.CylinderVolume

/-! Smooth, compactly supported products of a tangential test and a
scalar normal test in a translated, scaled cylinder. -/

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : Model.X n} {r : ℝ} {ψ : ℝ → ℝ} {f : tangentSpace v → ℝ}

def cylinderCutoff (hv : ‖v‖ = 1) (x : Model.X n) (r : ℝ)
    (f : tangentSpace v → ℝ) (ψ : ℝ → ℝ) (y : Model.X n) : ℝ :=
  f (r⁻¹ • chartCoordinate hv (y - x)) * ψ (r⁻¹ * inner ℝ v (y - x))

theorem cylinderCutoff_contDiff (hv : ‖v‖ = 1) (x : Model.X n) (r : ℝ)
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (cylinderCutoff hv x r f ψ) := by
  let L := r⁻¹ • chartCoordinate hv
  let B := r⁻¹ • innerSL ℝ v
  have h : ContDiff ℝ 1 (fun y : Model.X n => y - x) :=
    contDiff_id.sub contDiff_const
  exact (hf.comp (L.contDiff.comp h)).mul (hψ.comp (B.contDiff.comp h))

theorem cylinderCutoff_compact (hv : ‖v‖ = 1) (x : Model.X n) (hr : r ≠ 0)
    (hf : HasCompactSupport f) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (cylinderCutoff hv x r f ψ) := by
  let I : tangentSpace v × ℝ → Model.X n := fun z =>
    r • ((z.1 : Model.X n) + z.2 • v) + x
  have hi : Continuous I := by unfold I; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((hf.isCompact.prod hψ.isCompact).image hi)
  intro y hy
  have h := mul_ne_zero_iff.mp (show
    f (r⁻¹ • chartCoordinate hv (y - x)) * ψ (r⁻¹ * inner ℝ v (y - x)) ≠ 0 from hy)
  refine ⟨(r⁻¹ • chartCoordinate hv (y - x),r⁻¹ * inner ℝ v (y - x)),
    ⟨subset_tsupport _ h.1,subset_tsupport _ h.2⟩,?_⟩
  change r • (r⁻¹ • P v (y - x) + (r⁻¹ * inner ℝ v (y - x)) • v) + x = y
  rw [mul_smul,← smul_add,P_apply,sub_add_cancel,smul_inv_smul₀ hr,sub_add_cancel]

theorem cylinderCutoff_fderiv_normal (hv : ‖v‖ = 1) (x : Model.X n) (r : ℝ)
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) (y : Model.X n) :
    fderiv ℝ (cylinderCutoff hv x r f ψ) y v =
      r⁻¹ * (f (r⁻¹ • chartCoordinate hv (y-x)) * deriv ψ (r⁻¹ * inner ℝ v (y-x))) := by
  let L := r⁻¹ • chartCoordinate hv
  let B := r⁻¹ • innerSL ℝ v
  have hk := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have h₁ := (hf.differentiable one_ne_zero (L (y-x))).hasFDerivAt.comp y
    (L.hasFDerivAt.comp y hk)
  have h₂ := (hψ.differentiable one_ne_zero (B (y-x))).hasDerivAt.comp_hasFDerivAt y
    (B.hasFDerivAt.comp y hk)
  have hc : chartCoordinate hv v = 0 := by
    apply Subtype.ext
    change P v v = 0
    rw [P_apply,real_inner_self_eq_norm_sq,hv,one_pow,one_smul,sub_self]
  rw [show fderiv ℝ (cylinderCutoff hv x r f ψ) y = _ from (h₁.mul h₂).fderiv]
  change f (L (y-x)) * (deriv ψ (B (y-x)) * (r⁻¹ * inner ℝ v v)) +
    ψ (B (y-x)) * fderiv ℝ f (L (y-x)) (r⁻¹ • chartCoordinate hv v) =
      r⁻¹ * (f (L (y-x)) * deriv ψ (B (y-x)))
  rw [hc,smul_zero,map_zero,mul_zero,add_zero,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  ring

end Crossing.Contact
end
