module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open ContinuousLinearMap Metric MeasureTheory Function
open scoped Convolution NNReal ContDiff

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

/-- A normalized average at scale `r`, using a fixed integration variable. -/
noncomputable def moll (μ : Measure X) (p : X → ℝ) (F : X → X) (r : ℝ) (x : X) : X :=
  ∫ z, p z • F (x - r • z) ∂μ

/-- Change the integration variable by reflection and translation. -/
theorem moll_rescale (F : X → X) (p : X → ℝ) (r : ℝ) (x y : X) :
    moll μ p F r (x + r • y) = ∫ z, p (y - z) • F (x + r • z) ∂μ := by
  unfold moll
  rw [← integral_sub_left_eq_self _ μ y]
  have h (a b c : X) : a + b - (b - c) = a + c := by abel
  simp only [smul_sub, h]

/-- A nonnegative, compactly supported unit-mass kernel for the specified Haar measure. -/
theorem exists_unit_kernel (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ p : X → ℝ, ContDiff ℝ 2 p ∧ support p ⊆ ball 0 1 ∧
      (∀ z, 0 ≤ p z) ∧ ∫ z, p z ∂μ = 1 := by
  let φ : ContDiffBump (0 : X) := ⟨1 / 2, 1, half_pos one_pos, half_lt_self one_pos⟩
  have hi : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hp : 0 < ∫ z, φ z ∂μ := by
    rw [integral_pos_iff_support_of_nonneg φ.nonneg' hi, φ.support_eq]
    exact measure_ball_pos μ 0 one_pos
  let p : X → ℝ := fun t => φ t / ∫ z, φ z ∂μ
  have hs : support p ⊆ support φ := by
    unfold p
    rw [support_div]
    exact Set.inter_subset_left
  refine ⟨p, (φ.contDiff (n := 2)).div_const _, hs.trans φ.support_eq.subset,
    fun _ => div_nonneg φ.nonneg hp.le, ?_⟩
  unfold p
  rw [integral_div, div_self hp.ne']

/-- A vector mollification is twice continuously differentiable. It preserves
the Lipschitz bound and approximates the field uniformly at rate `L * r`. -/
theorem moll_smooth {F : X → X} {L : ℝ≥0} {p : X → ℝ} {r : ℝ}
    (hF : LipschitzWith L F) (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) (hr : 0 < r) :
    ContDiff ℝ 2 (moll μ p F r) ∧ LipschitzWith L (moll μ p F r) ∧
    ∀ x, dist (moll μ p F r x) (F x) ≤ (L : ℝ) * r := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable p μ := hp.continuous.integrable_of_hasCompactSupport hc
  let G : X → X := fun z => F (r • z)
  have hG : Continuous G := hF.continuous.comp (continuous_id.const_smul r)
  have heq : moll μ p F r = fun x => (p ⋆[lsmul ℝ ℝ, μ] G) (r⁻¹ • x) := by
    funext x
    rw [convolution_lsmul_swap]
    simpa only [G, smul_inv_smul₀ hr.ne', zero_add] using
      (moll_rescale (μ := μ) F p r 0 (r⁻¹ • x))
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    have hconv : ContDiff ℝ 2 (p ⋆[lsmul ℝ ℝ, μ] G) :=
      hc.contDiff_convolution_left _ (n := 2) hp hG.locallyIntegrable
    exact hconv.comp (contDiff_id.const_smul r⁻¹)
  · have hint (x : X) : Integrable (fun t => p t • F (x - r • t)) μ :=
      (hp.continuous.smul (hF.continuous.comp
        (continuous_const.sub (continuous_id.const_smul r)))).integrable_of_hasCompactSupport
          hc.smul_right
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold moll
    rw [dist_eq_norm, ← integral_sub (hint x) (hint y)]
    calc
      _ ≤ ∫ t, p t * ((L : ℝ) * dist x y) ∂μ := by
        apply norm_integral_le_of_norm_le (hi.mul_const _)
        apply Filter.Eventually.of_forall
        intro t
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hpos t), ← dist_eq_norm]
        apply mul_le_mul_of_nonneg_left _ (hpos t)
        simpa only [dist_sub_right] using hF.dist_le_mul (x - r • t) (y - r • t)
      _ = _ := by rw [integral_mul_const, hm, one_mul]
  · rw [heq]
    intro x
    apply dist_convolution_le (mul_nonneg L.coe_nonneg hr.le) hs hpos hm
      hG.aestronglyMeasurable
    intro y hy
    apply (hF.dist_le_mul (r • y) x).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    calc
      dist (r • y) x = dist (r • y) (r • r⁻¹ • x) := by rw [smul_inv_smul₀ hr.ne']
      _ = r * dist y (r⁻¹ • x) := by rw [dist_smul₀, Real.norm_of_nonneg hr.le]
      _ ≤ r := mul_le_of_le_one_right hr.le (mem_ball.mp hy).le

end Crossing.Contact
