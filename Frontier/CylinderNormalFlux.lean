import Frontier.CylinderCutoff
import Frontier.CompactNormalFlux
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! The flux through the oriented half-space has its exact tangential
normalization. This uses Euclidean measure also on a zero-dimensional
tangent space and does not require a nontriviality assumption. -/

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : Model.X n} {r : ℝ} {ψ : ℝ → ℝ} {f : tangentSpace v → ℝ}

theorem tangent_closedBall_volume (hv : ‖v‖ = 1) (s : ℝ) :
    volume.real (closedBall (0 : tangentSpace v) s) =
      volume.real (closedBall (0 : Model.X (n-1)) s) := by
  let e : tangentSpace v ≃ₗᵢ[ℝ] Model.X (n-1) :=
    ((stdOrthonormalBasis ℝ (tangentSpace v)).reindex (finCongr (tangentSpace_dim hv))).repr
  have heq := e.measurePreserving.measure_preimage
    (measurableSet_closedBall (x := e 0) (ε := s)).nullMeasurableSet
  rw [e.isometry.preimage_closedBall,map_zero] at heq
  exact congrArg ENNReal.toReal heq

theorem cylinderCutoff_integral_normal (hv : ‖v‖ = 1) (x : Model.X n)
    (hr : 0 < r) (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ψ 0 = 1) :
    (∫ y in {y | inner ℝ v (y - x) < 0}, fderiv ℝ (cylinderCutoff hv x r f ψ) y v) =
      r ^ (n - 1) * (∫ z, f z) := by
  let A := fun z : tangentSpace v => f (r⁻¹ • z)
  let B := fun t : ℝ => r⁻¹ * deriv ψ (r⁻¹ * t)
  let L := fun y : Model.X n => (chartCoordinate hv (y - x),inner ℝ v (y - x))
  let φ := fun p : tangentSpace v × ℝ => A p.1 * B p.2
  let D : Set (tangentSpace v × ℝ) := univ ×ˢ Iio 0
  have hm : MeasurePreserving L volume (volume.prod volume) :=
    cylinder_measurePreserving x hv
  have hφ : Continuous φ := by
    have hd := hψ.continuous_deriv le_rfl
    have h := hf.continuous
    unfold φ A B
    fun_prop
  have hs : MeasurableSet D := MeasurableSet.univ.prod measurableSet_Iio
  have hpre : L ⁻¹' D = {y | inner ℝ v (y - x) < 0} := by
    ext y
    simp [D,L]
  have hd : (fun y => fderiv ℝ (cylinderCutoff hv x r f ψ) y v) =
      fun y => φ (L y) := by
    funext y
    rw [cylinderCutoff_fderiv_normal hv x r hf hψ]
    unfold φ A B L
    dsimp only
    ring
  rw [hd,← hpre,← setIntegral_map hs hφ.aestronglyMeasurable hm.measurable.aemeasurable,
    hm.map_eq]
  change (∫ p in (univ : Set (tangentSpace v)) ×ˢ Iio (0:ℝ),
    A p.1 * B p.2 ∂volume.prod volume) = _
  rw [setIntegral_prod_mul,Measure.restrict_univ]
  unfold A B
  rw [scaled_normal_integral hψ hψc hr.ne',hψ0,mul_one,
    Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,tangentSpace_dim hv,smul_eq_mul]

end Crossing.Contact
end
