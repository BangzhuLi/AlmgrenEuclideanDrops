module

public import Frontier.RadialUnit
public import Frontier.RadialMean

@[expose] public section

/-! The radial kernel is fixed independently of the center and radius. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


theorem radial_pair_eq (hb : RadialUnit μ b) (hV : Continuous V) (y e : X) (t : ℝ) :
    radialPair μ b V y e t = inner ℝ (moll μ b V (-t) y) e := by
  have hi : Integrable (fun z => b z • V (y + t • z)) μ :=
    (hb.smooth.continuous.smul
      (hV.comp (continuous_const.add (continuous_id.const_smul t)))).integrable_of_hasCompactSupport
      hb.compact.smul_right
  rw [real_inner_comm e]
  simp only [moll,neg_smul,sub_neg_eq_add]
  change _ = innerSL ℝ e _
  rw [← (innerSL ℝ e).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_smul,innerSL_apply_apply,smul_eq_mul,real_inner_comm e,mul_comm]

/-- A curl-free Lipschitz field with divergence within M of any constant
has radial mean error at most M t. There is no dimension factor. -/
theorem radial_mean_error (hV : LipschitzWith L V) (hb : RadialUnit μ b)
    {c M : ℝ} (hM : 0 ≤ M) (y : X) (ht : 0 < t)
    (he : ∀ᵐ x ∂μ, x ∈ ball y t →
      (fderiv ℝ V x).toLinearMap.IsSymmetric ∧ |traceDiv V x - c| ≤ M) :
    ‖moll μ b V (-t) y - V y‖ ≤ M * t := by
  let d := moll μ b V (-t) y - V y
  have h := radial_pair_error hV hb hM y d ht he
  rw [radial_pair_eq hb hV.continuous,← inner_sub_left] at h
  change |inner ℝ d d| ≤ _ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  change ‖d‖ ≤ _
  by_cases hd : d = 0
  · rw [hd,norm_zero]
    positivity
  exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hd)).mp (by
    rw [← sq,mul_right_comm M]
    exact h)

/-- Exact weighted mean for constant divergence, in particular for a
Lipschitz gradient with zero Laplacian almost everywhere in a ball. -/
theorem radial_mean_eq (hV : LipschitzWith L V) (hb : RadialUnit μ b)
    {c : ℝ} (y : X) (ht : 0 < t)
    (he : ∀ᵐ x ∂μ, x ∈ ball y t →
      (fderiv ℝ V x).toLinearMap.IsSymmetric ∧ traceDiv V x = c) :
    moll μ b V (-t) y = V y := by
  have h := radial_mean_error (c := c) hV hb le_rfl y ht (M := 0)
    (he.mono fun _ h hy => ⟨(h hy).1,by rw [(h hy).2, sub_self,abs_zero]⟩)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Crossing.Contact
end
