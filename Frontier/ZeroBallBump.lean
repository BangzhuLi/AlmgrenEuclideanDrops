module

public import Frontier.PerimeterTest
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)} {y x : Model.X n} {r s : ℝ}

/-- A translated scalar bump times a fixed vector is an admissible
localized test. Its divergence has the negative sign from x - z. -/
private theorem shifted_bump_test (φ : ContDiffBump (0 : Model.X n))
    (hx : dist x y + φ.rOut < r) {v : Model.X n} (hv : ‖v‖ ≤ 1) :
    Model.test (fun z => φ (x-z) • v) (ball y r) ∧
      ∀ z, traceDiv (fun w => φ (x-w) • v) z = -(fderiv ℝ φ (x-z) v) := by
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  let W := fun z => φ (x-z) • v
  have hs : Function.support W ⊆ closedBall x φ.rOut := by
    intro z hz
    have h : x-z ∈ Function.support φ := by
      intro he
      exact hz (by simp [W,he])
    rw [φ.support_eq, mem_ball, dist_zero_right] at h
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h.le
  refine ⟨⟨(hφ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
    (closure_minimal hs isClosed_closedBall).trans ?_, ?_⟩, ?_⟩
  · intro z hz
    exact mem_ball.mpr ((dist_triangle z x y).trans_lt
      (by linarith only [mem_closedBall.mp hz, hx]))
  · intro z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_right φ.nonneg hv).trans φ.le_one
  · intro z
    have hd := ((hφ.differentiable one_ne_zero) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
    have hw := hd.smul_const v
    unfold traceDiv
    rw [show (fun w => φ (x-w) • v) = (fun w => (φ ∘ (fun t => x-t)) w • v) from rfl,
      hw.fderiv]
    change LinearMap.trace ℝ (Model.X n)
      (((fderiv ℝ φ (x-z)).comp (-ContinuousLinearMap.id ℝ (Model.X n))).toLinearMap.smulRight v) = _
    rw [LinearMap.trace_smulRight]
    simp

private def ballSmooth (E : Set (Model.X n)) (φ : ContDiffBump (0 : Model.X n)) :=
  E.indicator (fun _ => (1:ℝ)) ⋆[lsmul ℝ ℝ, volume] (φ : Model.X n → ℝ)

private theorem ballSmooth_deriv (hE : MeasurableSet E) (φ : ContDiffBump (0 : Model.X n))
    (x : Model.X n) :
    DifferentiableAt ℝ (ballSmooth E φ) x ∧
      ∀ v, fderiv ℝ (ballSmooth E φ) x v = ∫ z in E, fderiv ℝ φ (x-z) v := by
  have hi : LocallyIntegrable (E.indicator (fun _ => (1:ℝ))) volume :=
    (locallyIntegrable_const _).indicator hE
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  have hd := φ.hasCompactSupport.hasFDerivAt_convolution_right
    (lsmul ℝ ℝ (E := ℝ)) hi hφ x
  refine ⟨hd.differentiableAt, ?_⟩
  intro v
  unfold ballSmooth
  rw [hd.fderiv, convolution_precompR_apply _ hi (φ.hasCompactSupport.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero), convolution, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ E <;> simp [hz, lsmul_apply]

private theorem ballSmooth_zero (hE : MeasurableSet E)
    (hZ : ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0)
    (φ : ContDiffBump (0 : Model.X n)) (hx : dist x y + φ.rOut < r) :
    fderiv ℝ (ballSmooth E φ) x = 0 := by
  let D := fderiv ℝ (ballSmooth E φ) x
  have hn (v : Model.X n) (hv : ‖v‖ ≤ 1) : 0 ≤ D v := by
    obtain ⟨ht,hd⟩ := shifted_bump_test φ hx hv
    have h := hZ _ ht
    simp_rw [hd] at h
    rw [integral_neg, neg_nonpos] at h
    exact h.trans_eq ((ballSmooth_deriv hE φ x).2 v).symm
  have hzero (v : Model.X n) (hv : ‖v‖ ≤ 1) : D v = 0 := by
    have h := hn (-v) (by simpa using hv)
    rw [map_neg, neg_nonneg] at h
    exact le_antisymm h (hn v hv)
  apply ContinuousLinearMap.ext
  intro v
  change D v = 0
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have h := hzero (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hp.ne'])
  rw [map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hp.ne')

private theorem ballSmooth_eq (hE : MeasurableSet E)
    (hZ : ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0)
    (φ : ContDiffBump (0 : Model.X n)) {w : Model.X n}
    (hx : dist x y + φ.rOut < r) (hw : dist w y + φ.rOut < r) :
    ballSmooth E φ x = ballSmooth E φ w := by
  refine isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball y (r - φ.rOut)).isPreconnected (𝕜 := ℝ)
    (fun z _ => (ballSmooth_deriv hE φ z).1.differentiableWithinAt) ?_
    (mem_ball.mpr (lt_sub_iff_add_lt.mpr hx)) (mem_ball.mpr (lt_sub_iff_add_lt.mpr hw))
  exact fun _ hz => ballSmooth_zero hE hZ φ (lt_sub_iff_add_lt.mp (mem_ball.mp hz))

private theorem ballSmooth_bounds (hE : MeasurableSet E)
    (φ : ContDiffBump (0 : Model.X n)) (x : Model.X n) :
    volume.real (E ∩ closedBall x φ.rIn) ≤ ballSmooth E φ x ∧
    ballSmooth E φ x ≤ volume.real (E ∩ closedBall x φ.rOut) := by
  let f := fun z => φ (x-z)
  have hi : Integrable f volume := by
    have hc : Continuous f := φ.continuous.comp (continuous_const.sub continuous_id)
    apply hc.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut) ?_
    intro z hz
    have h : x-z ∈ Function.support φ := hz
    rw [φ.support_eq, mem_ball, dist_zero_right] at h
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h.le
  have he : ballSmooth E φ x = ∫ z in E, f z := by
    unfold ballSmooth
    rw [convolution, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ E <;> simp [hz, lsmul_apply, f]
  have hc (s : ℝ) : Integrable ((closedBall x s).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hm (s : ℝ) : volume.real (E ∩ closedBall x s) =
      ∫ z in E, (closedBall x s).indicator (fun _ => (1:ℝ)) z := by
    rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  rw [he, hm, hm]
  constructor
  · refine integral_mono (hc _).integrableOn hi.integrableOn ?_
    intro z
    by_cases hz : z ∈ closedBall x φ.rIn
    · rw [indicator_of_mem hz]
      have h : x-z ∈ closedBall 0 φ.rIn := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
        exact mem_closedBall.mp hz
      exact (φ.one_of_mem_closedBall h).ge
    · rw [indicator_of_notMem hz]
      exact φ.nonneg
  · refine integral_mono hi.integrableOn (hc _).integrableOn ?_
    intro z
    by_cases hz : z ∈ closedBall x φ.rOut
    · rw [indicator_of_mem hz]
      exact φ.le_one
    · rw [indicator_of_notMem hz]
      exact (φ.zero_of_le_dist (x := x-z) (by
        rw [dist_zero_right, ← dist_eq_norm, dist_comm]
        exact (lt_of_not_ge (mt mem_closedBall.mpr hz)).le)).le

/-- Comparison at two different centres, with a gap between the inner
and outer radii to accommodate a smooth test function. -/
theorem zero_test_ball_mass_le (hE : MeasurableSet E)
    (hZ : ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0)
    {w : Model.X n} {t : ℝ} (hs : 0 < s) (hst : s < t)
    (hx : dist x y + t < r) (hw : dist w y + t < r) :
    volume.real (E ∩ closedBall x s) ≤ volume.real (E ∩ closedBall w t) := by
  let φ : ContDiffBump (0 : Model.X n) := ⟨s,t,hs,hst⟩
  exact ((ballSmooth_bounds hE φ x).1.trans_eq (ballSmooth_eq hE hZ φ hx hw)).trans
    (ballSmooth_bounds hE φ w).2

end Crossing.Contact
end
