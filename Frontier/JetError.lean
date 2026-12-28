import Frontier.JetParts

/-! Error in replacing a weak derivative by its affine jet at one point. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

theorem DirectionalMeasureOn.affine_error (hm : DirectionalMeasureOn U Y v w μ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hu : tsupport f ⊆ U)
    {R D B : ℝ} (hR : tsupport f ⊆ closedBall x R) (hD : 0 ≤ D)
    (hd : ∀ y, ‖fderiv ℝ f y‖ ≤ D)
    (hb : ∀ᵐ y ∂volume, y ∈ closedBall x R → ‖Y y - (Y x + A (y-x))‖ ≤ B) :
    |(∫ y, f y ∂μ) - (∫ y, f y) * inner ℝ (A v) w| ≤
      volume.real (closedBall x R) * (D * ‖v‖ * (B * ‖w‖)) := by
  obtain ⟨hi,he⟩ := hm f hf hc hu
  obtain ⟨hj,hj'⟩ := affine_directional_test A (Y x) x v w hf hc
  let M := D * ‖v‖ * (B * ‖w‖)
  let g := (closedBall x R).indicator (fun _ => M)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hgi : (∫ y, g y) = volume.real (closedBall x R) * M := by
    unfold g
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  rw [he,hj',neg_sub_neg,abs_sub_comm,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq hgi
  filter_upwards [hb] with y hy
  by_cases hy' : y ∈ closedBall x R
  · unfold g
    rw [indicator_of_mem hy',← mul_sub,← inner_sub_left,norm_mul]
    unfold M
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · exact ((fderiv ℝ f y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hd y) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hy hy') (norm_nonneg _))
  unfold g
  rw [indicator_of_notMem hy',fderiv_of_notMem_tsupport ℝ (mt (@hR y) hy')]
  simp

end Crossing.Contact
end
