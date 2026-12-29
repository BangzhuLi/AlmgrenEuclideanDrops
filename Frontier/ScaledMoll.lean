module

public import Frontier.MollSequence

@[expose] public section

/-! Uniform spatial control of scaled derivatives of a fixed mollification.
The bound uses only the first derivative of the chosen compact kernel. -/
open Set Filter MeasureTheory Metric
open scoped NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {F : X → X} {L : ℝ≥0} {p : X → ℝ} {h : ℝ}

/-- Differentiate the difference of two mollified values after translating
both centers by the same scaled displacement. -/
theorem scaled_moll_fderiv_sub (hF : LipschitzWith L F) (hp : ContDiff ℝ 2 p)
    (hs : Function.support p ⊆ ball 0 1) (hpos : ∀ z, 0 ≤ p z)
    (hm : ∫ z, p z ∂μ = 1) (hh : 0 < h) (x x' : X) :
    h • fderiv ℝ (moll μ p F h) x - h • fderiv ℝ (moll μ p F h) x' =
      ∫ z, (fderiv ℝ p (-z)).smulRight (F (x + h • z) - F (x' + h • z)) ∂μ := by
  have hcp : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi (u y : X) : Integrable (fun z => p z • F (u + h • (y - z))) μ :=
    (hp.continuous.smul (hF.continuous.comp
      (continuous_const.add ((continuous_const.sub continuous_id).const_smul h)))).integrable_of_hasCompactSupport
          hcp.smul_right
  have hc := (moll_smooth hF hp hs hpos hm hh).1
  have hd (u : X) : HasFDerivAt (fun y : X => moll μ p F h (u + h • y))
      (h • fderiv ℝ (moll μ p F h) u) 0 := by
    have ha : HasFDerivAt (fun y : X => u + h • y)
        (h • ContinuousLinearMap.id ℝ X) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : X)).const_smul h).const_add u
    have hg := (hc.differentiable (by norm_num) (u + h • (0 : X))).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      smul_zero, add_zero, Function.comp_def] using hg.comp 0 ha
  let G := fun z => F (x + h • z) - F (x' + h • z)
  have hg : Continuous G := by
    have hc' := hF.continuous
    unfold G
    fun_prop
  have he : (fun y : X => moll μ p F h (x + h • y) - moll μ p F h (x' + h • y)) =
      (fun y => ∫ z, p (y - z) • G z ∂μ) := by
    funext y
    rw [moll_rescale, moll_rescale]
    have swap (A : X → X) : (∫ z, p (y - z) • A z ∂μ) = ∫ z, p z • A (y-z) ∂μ := by
      rw [← integral_sub_left_eq_self (fun z => p (y-z) • A z) μ y]
      simp only [sub_sub_self]
    rw [swap (fun z => F (x + h • z)), swap (fun z => F (x' + h • z)), swap G,
      ← integral_sub (hi x y) (hi x' y)]
    simp only [G, smul_sub]
  have hd' := (hd x).sub (hd x')
  change HasFDerivAt (fun y : X => moll μ p F h (x + h • y) - moll μ p F h (x' + h • y)) _ _ at hd'
  rw [he] at hd'
  exact hd'.unique (kernel_deriv (μ := μ) hg hp hs)

/-- The first derivative of the kernel controls spatial oscillation at
all positive scales. No derivative of the original field is needed. -/
theorem scaled_moll_lip (hF : LipschitzWith L F) (hp : ContDiff ℝ 2 p)
    (hs : Function.support p ⊆ ball 0 1) (hpos : ∀ z, 0 ≤ p z)
    (hm : ∫ z, p z ∂μ = 1) :
    ∃ B : ℝ≥0, ∀ h : ℝ, 0 < h →
      LipschitzWith B (fun x => h • fderiv ℝ (moll μ p F h) x) := by
  have hcp : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable (fun z => ‖fderiv ℝ p (-z)‖) μ :=
    ((hp.continuous_fderiv (by decide)).integrable_of_hasCompactSupport
      (μ := μ) (hcp.fderiv ℝ)).comp_neg.norm
  let B := ∫ z, ‖fderiv ℝ p (-z)‖ ∂μ
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨⟨B * L, mul_nonneg hB L.coe_nonneg⟩, ?_⟩
  intro h hh
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, scaled_moll_fderiv_sub hF hp hs hpos hm hh x y]
  change _ ≤ (B * (L : ℝ)) * dist x y
  rw [mul_assoc]
  unfold B
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  refine Eventually.of_forall fun z => ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ← dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [dist_add_right] using hF.dist_le_mul (x + h • z) (y + h • z)

end Crossing.Contact
end
