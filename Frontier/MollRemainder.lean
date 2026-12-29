module

public import Frontier.KernelDerivative
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set MeasureTheory MeasureTheory.Measure Filter Function Metric
open scoped Topology NNReal ContDiff

noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]


/-- Subtract an affine function before differentiating the convolution.
A unit-mass kernel preserves the linear part, with no moment or symmetry
assumption on the kernel. -/
private theorem moll_affine_sub {H : X → X} {p : X → ℝ} (hH : Continuous H)
    (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1) (hm : ∫ z, p z ∂μ = 1)
    (c : X) (D : X →L[ℝ] X) :
    fderiv ℝ (fun y : X => ∫ z, p (y-z) • H z ∂μ) 0 - D =
      ∫ z, (fderiv ℝ p (-z)).smulRight (H z - c - D z) ∂μ := by
  have hcp : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans ball_subset_closedBall)
  have hi (A : X → X) (ha : Continuous A) : Integrable (fun z => p z • A z) μ :=
    (hp.continuous.smul ha).integrable_of_hasCompactSupport hcp.smul_right
  let R := fun z => H z - c - D z
  let J := fun A : X → X => fun y : X => ∫ z, p (y-z) • A z ∂μ
  have hswap (A : X → X) (y : X) : J A y = ∫ z, p z • A (y-z) ∂μ := by
    unfold J
    rw [← integral_sub_left_eq_self _ μ y]
    simp only [sub_sub_self]
  let d := ∫ z, p z • D z ∂μ
  have he : J R = fun y => J H y - c - (D y - d) := by
    funext y
    have hhy := hi (fun z => H (y-z)) (hH.comp (continuous_const.sub continuous_id))
    have hc := hi (fun _ => c) continuous_const
    have hdy := hi (fun _ => D y) continuous_const
    have hd := hi D D.continuous
    rw [hswap, hswap]
    unfold R d
    simp only [map_sub, smul_sub]
    rw [integral_sub (hhy.sub' hc) (hdy.sub' hd), integral_sub hhy hc,
      integral_sub hdy hd, integral_smul_const, integral_smul_const, hm, one_smul, one_smul]
  have hr : Continuous R := (hH.sub continuous_const).sub D.continuous
  have h1 : HasFDerivAt (J R) (fderiv ℝ (J H) 0 - D) 0 := by
    rw [he]
    have hd : HasFDerivAt (J H) (fderiv ℝ (J H) 0) 0 :=
      (kernel_deriv (μ := μ) hH hp hs).differentiableAt.hasFDerivAt
    exact (hd.sub_const c).sub (D.hasFDerivAt.sub_const d)
  exact h1.unique (kernel_deriv (μ := μ) hr hp hs)

/-- At a differentiability point the first-order error is uniform on the
scaled support of the kernel derivative. -/
private theorem moll_remainder_bound {F : X → X} {p : X → ℝ} {x : X}
    (hd : DifferentiableAt ℝ F x) (hp : ContDiff ℝ 2 p)
    (hs : support p ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖∫ z, (fderiv ℝ p (-z)).smulRight
        (F (x + r • z) - F x - (r • fderiv ℝ F x) z) ∂μ‖ ≤
        (∫ z, ‖fderiv ℝ p (-z)‖ ∂μ) * (ε * r) := by
  have hcp : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans ball_subset_closedBall)
  have hi : Integrable (fun z => ‖fderiv ℝ p (-z)‖) μ :=
    ((hp.continuous_fderiv (by decide)).integrable_of_hasCompactSupport
      (μ := μ) (hcp.fderiv ℝ)).comp_neg.norm
  have hsupport : support (fderiv ℝ p) ⊆ closedBall 0 1 :=
    subset_closure.trans ((tsupport_fderiv_subset ℝ).trans
      (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall))
  have hlin := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt).def hε
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hlin
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const (ε * r))
  apply Eventually.of_forall
  intro z
  rw [ContinuousLinearMap.norm_smulRight_apply]
  by_cases hz : fderiv ℝ p (-z) = 0
  · rw [hz, norm_zero, zero_mul, zero_mul]
  have hz' : ‖z‖ ≤ 1 := by
    simpa only [mem_closedBall_zero_iff, norm_neg] using hsupport (show -z ∈ support _ from hz)
  have hrz : ‖r • z‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le hz'
  have herr : ‖F (x + r • z) - F x - fderiv ℝ F x (r • z)‖ ≤ ε * ‖r • z‖ :=
    hball (mem_ball_zero_iff.mpr (hrz.trans_lt hr.2))
  rw [map_smul] at herr
  exact mul_le_mul_of_nonneg_left
    (herr.trans (mul_le_mul_of_nonneg_left hrz hε.le)) (norm_nonneg _)

/-- At an ordinary differentiability point of a continuous field, rescaled
derivatives of its mollifications converge to the derivative of the field.
Only the integral, support and regularity of the kernel are used. -/
theorem moll_remainder {F : X → X} {p : X → ℝ} {x : X} (hc : Continuous F)
    (hd : DifferentiableAt ℝ F x) (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1)
    (hm : ∫ z, p z ∂μ = 1) :
    Tendsto (fun r : ℝ => r⁻¹ • fderiv ℝ
      (fun y : X => ∫ z, p (y-z) • F (x + r • z) ∂μ) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := ∫ z, ‖fderiv ℝ p (-z)‖ ∂μ
  obtain ⟨a,ha,haε⟩ := exists_pos_mul_lt hε M
  filter_upwards [moll_remainder_bound (μ := μ) hd hp hs ha, self_mem_nhdsWithin]
    with r hbound hr
  have hr' : 0 < r := hr
  let H := fun z => F (x + r • z)
  have hH : Continuous H := hc.comp (continuous_const.add (continuous_const.smul continuous_id))
  let D := fderiv ℝ F x
  let L := fderiv ℝ (fun y : X => ∫ z, p (y-z) • H z ∂μ) 0
  have hstep : ‖L - r • D‖ ≤ M * (a * r) := by
    rw [show L - r • D = _ from moll_affine_sub hH hp hs hm (F x) (r • D)]
    exact hbound
  change dist (r⁻¹ • L) D < ε
  rw [dist_eq_norm, show r⁻¹ • L - D = r⁻¹ • (L - r • D) by
    rw [smul_sub, inv_smul_smul₀ hr'.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),
    inv_mul_lt_iff₀ hr']
  exact hstep.trans_lt (by rw [← mul_assoc, mul_comm r]; exact mul_lt_mul_of_pos_right haε hr')

end Crossing.Contact
end

