module

public import Frontier.VectorSmooth
public import Frontier.AffineNull
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Set MeasureTheory Filter Metric ContinuousLinearMap
open scoped Topology NNReal Convolution

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

/-- Smoothing a potential at a fixed scale, with a kernel independent of the scale. -/
noncomputable def potentialMoll (μ : Measure X) (p f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  ∫ z, p z * f (x - r • z) ∂μ

/-- Mollification preserves convexity and the global Lipschitz bound. The
gradient of the mollified potential is exactly the mollified gradient, at
every point, although the original potential need only be Lipschitz. -/
theorem smooth_potential_moll {f : X → ℝ} {L : ℝ≥0} {p : X → ℝ} {r : ℝ}
    (hf : LipschitzWith L f) (hc : ConvexOn ℝ univ f)
    (hp : ContDiff ℝ 2 p) (hs : Function.support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) (hr : 0 < r) :
    let g := potentialMoll μ p f r
    ContDiff ℝ 2 g ∧ ConvexOn ℝ univ g ∧ LipschitzWith L g ∧
      gradient g = moll μ p (gradient f) r := by
  have hcp : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable p μ := hp.continuous.integrable_of_hasCompactSupport hcp
  let F : X → X → ℝ := fun x z => p z * f (x - r • z)
  have hint (x : X) : Integrable (F x) μ :=
    (hp.continuous.mul (hf.continuous.comp
      (continuous_const.sub (continuous_id.const_smul r)))).integrable_of_hasCompactSupport
        hcp.mul_right
  have hbound (x y z : X) : ‖F x z - F y z‖ ≤ (p z * (L : ℝ)) * ‖x - y‖ := by
    unfold F
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hpos z), mul_assoc, ← dist_eq_norm,
      ← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (hpos z)
    simpa only [dist_sub_right] using hf.dist_le_mul (x - r • z) (y - r • z)
  refine ⟨?_, ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · let G := fun z : X => f (r • z)
    have hG : Continuous G := hf.continuous.comp (continuous_id.const_smul r)
    have he : potentialMoll μ p f r = fun x => (p ⋆[lsmul ℝ ℝ, μ] G) (r⁻¹ • x) := by
      funext x
      simp only [potentialMoll, convolution_def, lsmul_apply, G, smul_sub,
        smul_inv_smul₀ hr.ne', smul_eq_mul]
    rw [he]
    have hconv : ContDiff ℝ 2 (p ⋆[lsmul ℝ ℝ, μ] G) :=
      hcp.contDiff_convolution_left _ (n := 2) hp hG.locallyIntegrable
    exact hconv.comp (contDiff_id.const_smul r⁻¹)
  · intro x _ y _ a b ha hb hab
    change (∫ z, F (a • x + b • y) z ∂μ) ≤ a * (∫ z, F x z ∂μ) + b * (∫ z, F y z ∂μ)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
    apply integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b))
    intro z
    have h := hc.2 (mem_univ (x - r • z)) (mem_univ (y - r • z)) ha hb hab
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul,
      smul_eq_mul, smul_eq_mul] at h
    dsimp only [F, Pi.add_apply]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (hpos z)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (∫ z, F x z ∂μ) (∫ z, F y z ∂μ) ≤ _
    rw [dist_eq_norm, ← integral_sub (hint x) (hint y)]
    calc
      _ ≤ ∫ z, (p z * (L : ℝ)) * ‖x - y‖ ∂μ :=
        norm_integral_le_of_norm_le ((hi.mul_const _).mul_const _)
          (Eventually.of_forall (hbound x y))
      _ = _ := by rw [integral_mul_const, integral_mul_const, hm, one_mul, dist_eq_norm]
  · funext x
    let D := fun z : X => p z • fderiv ℝ f (x - r • z)
    have hD : AEStronglyMeasurable D μ :=
      (hp.continuous.measurable.smul ((measurable_fderiv ℝ f).comp
        (continuous_const.sub (continuous_id.const_smul r)).measurable)).aestronglyMeasurable
    have hdiff : ∀ᵐ z ∂μ, HasFDerivAt (fun y => F y z) (D z) x := by
      have hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ f (x - r • z) :=
        ae_affine_sub_smul (S := {y | DifferentiableAt ℝ f y})
          hf.ae_differentiableAt x hr.ne'
      filter_upwards [hd] with z hz
      have h := hz.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (r • z))
      rw [ContinuousLinearMap.comp_id] at h
      exact h.const_mul (p z)
    have hder := hasFDerivAt_integral_of_dominated_loc_of_lip'
      (F := F) (x₀ := x) (bound := fun z => p z * (L : ℝ)) (s := univ) univ_mem
      (fun y _ => (hint y).aestronglyMeasurable) (hint x) hD
      (Eventually.of_forall fun z y _ => hbound y x z) (hi.mul_const _) hdiff
    let R := (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry
    change R (fderiv ℝ (fun y => ∫ z, F y z ∂μ) x) = ∫ z, p z • gradient f (x - r • z) ∂μ
    rw [hder.2.fderiv, ← R.integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall fun z => R.map_smul (p z) (fderiv ℝ f (x-r • z)))

end Crossing.Contact
