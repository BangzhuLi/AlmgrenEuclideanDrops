module

public import Frontier.TubeLevel

@[expose] public section

/-! A smooth family for every convex minimizer. The levels have not yet been chosen to match volume. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {k : Model.X n → ℝ} {h : ℝ}

theorem kernel_mean_error {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : X → ℝ} {F : X → E} {w : E} {D : ℝ}
    (hi : Integrable q μ) (hp : ∀ z, 0 ≤ q z) (hm : ∫ z, q z ∂μ = 1)
    (hF : Integrable (fun z => q z • F z) μ)
    (hb : ∀ᵐ z ∂μ, q z ≠ 0 → ‖F z - w‖ ≤ D) :
    ‖(∫ z, q z • F z ∂μ) - w‖ ≤ D := by
  have hw : (∫ z, q z • w ∂μ) = w := by rw [integral_smul_const,hm,one_smul]
  calc
    _ = ‖∫ z, q z • F z - q z • w ∂μ‖ := by
      rw [integral_sub hF (hi.smul_const w),hw]
    _ ≤ ∫ z, q z * D ∂μ := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      filter_upwards [hb] with z hz
      by_cases he : q z = 0
      · simp [he]
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hp z)]
      exact mul_le_mul_of_nonneg_left (hz he) (hp z)
    _ = _ := by rw [integral_mul_const,hm,one_mul]

theorem tubeLevel_value (hn : 1 ≤ n) (hk : Model.body K)
    (hp : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h) (x : Model.X n) :
    signedSupport K x - h ≤ tubeLevel K k h x ∧
    tubeLevel K k h x ≤ signedSupport K x + h + (h/2)*‖x‖^2 := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hd := (continuous_signedSupport hn hk).comp
    (continuous_const (y := x) |>.sub (continuous_id.const_smul h))
  have hi := (hp.smul hd).integrable_of_hasCompactSupport (μ := volume) hc.smul_right
  have he : |potentialMoll volume k (signedSupport K) h x - signedSupport K x| ≤ h := by
    rw [← Real.norm_eq_abs]
    apply kernel_mean_error (F := fun z => signedSupport K (x - h • z))
      (hp.integrable_of_hasCompactSupport hc) hpos hm hi
    filter_upwards with z hz
    have hz' : ‖z‖ < 1 := by simpa using hs hz
    rw [norm_sub_rev]
    refine (lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk)
      x (x - h • z)).trans ?_
    rw [NNReal.coe_one,one_mul,sub_sub_cancel,norm_smul_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le hz'.le
  unfold tubeLevel levelTilt
  constructor
  · linarith only [(abs_le.mp he).1,show 0 ≤ h/2 * ‖x‖^2 by positivity]
  · linarith only [(abs_le.mp he).2]

/-- The constants, smooth kernel and scale threshold are all obtained
from the original minimizer. The conclusion is simultaneous in x and h. -/
theorem convex_min_smooth_levels (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ (r M δ : ℝ) (k : Model.X n → ℝ), 0 < r ∧ 0 < M ∧ 0 < δ ∧ InnerSpheres K r ∧
      ContDiff ℝ ∞ k ∧ Function.support k ⊆ ball 0 1 ∧ (∀ z, 0 ≤ k z) ∧
      (∫ z, k z) = 1 ∧ (∀ z, k (-z) = k z) ∧
      ∀ h : ℝ, 0 < h → h < δ →
        let φ := tubeLevel K k h
        ContDiff ℝ ∞ φ ∧
        (∀ x w, h * ‖w‖^2 ≤ inner ℝ (fderiv ℝ (gradient φ) x w) w) ∧
        (∀ x, signedSupport K x - h ≤ φ x ∧
          φ x ≤ signedSupport K x + h + (h/2)*‖x‖^2) ∧
        (∀ x, |signedSupport K x| < r/8 →
          1/2 ≤ ‖gradient φ x‖ ∧
          |Model.divField (Model.normal φ) x + g x - surfacePressure K g| ≤
            M * (|signedSupport K x| + h)) := by
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  obtain ⟨M,δ,hM,hδ,hq⟩ := tubeLevel_residual hn hm.1 hr hs hg.1.locallyLipschitz
    (convex_min_prescribed_ae hn hv hg hm)
  obtain ⟨k,hk,hsub,hpos,hi,he⟩ := exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  refine ⟨r,M,δ,k,hr,hM,hδ,hs,hk,hsub,hpos,hi,he,?_⟩
  intro h hh hd φ
  obtain ⟨hf,hess⟩ := tubeLevel_smooth_strict hn hm.1 hk hsub hpos hi hh
  exact ⟨hf,hess,tubeLevel_value hn hm.1 hk.continuous hsub hpos hi hh,
    hq k (hk.of_le (by norm_num)) hsub hpos hi h hh hd⟩

end Crossing.Contact
end
