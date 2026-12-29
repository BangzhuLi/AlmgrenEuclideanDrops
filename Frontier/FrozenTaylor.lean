module

public import Frontier.RadialTaylor

@[expose] public section

/-! Taylor bound for a single ellipsoidal smoothing of a Lipschitz field.
Both the mean at the base point and the translated mean use the same
fixed frame. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


variable {R : X →L[ℝ] X} {x : X}

/-- Taylor estimate in a uniformly controlled coordinate system. -/
theorem frozen_taylor (hV : LipschitzWith L V)
    (hb : RadialUnit μ b) (hD : R.det ≠ 0) (hR : ‖R‖ ≤ 1)
    (hc : ∀ a, ‖a‖ ≤ 2 * ‖R a‖) (x : X) (ht : 0 < t) :
    ∃ P : X →L[ℝ] X, ∀ w,
      ‖frozenMean μ b R V t (x+w) - frozenMean μ b R V t x - P w‖ ≤
        radialKernelCost μ b * ((L:ℝ)*t) * (2 * ‖w‖ / t)^2 := by
  let E := LinearMap.equivOfDetNeZero R.toLinearMap hD
  let S := t⁻¹ • E.symm.toLinearMap.toContinuousLinearMap
  let F := fun z : X => V (x + t • R z)
  have hF : LipschitzWith (L * ‖t‖₊) F := by
    refine hV.comp (LipschitzWith.of_dist_le_mul fun z v => ?_)
    rw [dist_add_left,dist_smul₀]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
    exact (R.lipschitzWith.dist_le_mul z v).trans
      (mul_le_of_le_one_left dist_nonneg hR)
  have he (w : X) : t • R (S w) = w := by
    change t • R (t⁻¹ • E.symm w) = w
    rw [map_smul,smul_inv_smul₀ ht.ne']
    exact E.apply_symm_apply _
  have hS (w : X) : ‖S w‖ ≤ 2 * ‖w‖ / t := by
    have ha := congrArg norm (he w)
    rw [norm_smul,Real.norm_of_nonneg ht.le] at ha
    rw [le_div_iff₀ ht,← ha,mul_comm ‖S w‖,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc _) ht.le
  let J := radialFlatMean μ b F
  have hm (w : X) : J (S w) = frozenMean μ b R V t (x+w) := by
    simp only [J,radialFlatMean,F,frozenMean,map_add,smul_add,he,add_assoc]
  have hm₀ := hm 0
  rw [map_zero,add_zero] at hm₀
  refine ⟨(fderiv ℝ J 0).comp S,fun w => ?_⟩
  rw [← hm w,← hm₀,ContinuousLinearMap.comp_apply]
  have h := radial_flat_taylor hb hF (S w)
  rw [NNReal.coe_mul,coe_nnnorm,Real.norm_of_nonneg ht.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hS w) 2)
    (mul_nonneg (radialKernelCost_nonneg _ _) (by positivity)))

end Crossing.Contact
end
