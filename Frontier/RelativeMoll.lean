module

public import Frontier.MollSequence
public import Frontier.AffineNull
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith

@[expose] public section

open ContinuousLinearMap Set MeasureTheory MeasureTheory.Measure Filter Function Metric
open scoped Topology NNReal ContDiff Convolution

noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]


private theorem loc_int_bdd {H : X → X} {B : ℝ} (hH : Measurable H)
    (hB : ∀ z, ‖H z‖ ≤ B) : LocallyIntegrable H μ := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have hc : IntegrableOn (fun _ => B) K μ := integrableOn_const hk.measure_lt_top.ne
  exact hc.mono' hH.aestronglyMeasurable (Eventually.of_forall hB)

private theorem kernel_deriv_loc {F : X → X} {p : X → ℝ} (hc : LocallyIntegrable F μ)
    (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1) :
    HasFDerivAt (fun y : X => ∫ z, p (y-z) • F z ∂μ)
      (∫ z, (fderiv ℝ p (-z)).smulRight (F z) ∂μ) 0 := by
  have hcp : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans ball_subset_closedBall)
  have h := hcp.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E := X)).flip
    hc (hp.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) (0 : X)
  simp only [MeasureTheory.convolution, zero_sub] at h
  exact h

/-- Smoothing a bounded measurable field does not require continuity of
any representative of that field. -/
theorem moll_contDiff_bdd {F : X → X} {p : X → ℝ} {B r : ℝ}
    (hmF : Measurable F) (hb : ∀ y, ‖F y‖ ≤ B) (hp : ContDiff ℝ 2 p)
    (hs : support p ⊆ ball 0 1) (hr : 0 < r) :
    ContDiff ℝ 2 (moll μ p F r) := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  let G : X → X := fun z => F (r • z)
  have hG : LocallyIntegrable G μ :=
    loc_int_bdd (hmF.comp (continuous_id.const_smul r).measurable) (fun _ => hb _)
  have heq : moll μ p F r = fun x => (p ⋆[lsmul ℝ ℝ, μ] G) (r⁻¹ • x) := by
    funext x
    rw [convolution_lsmul_swap]
    simpa only [G, smul_inv_smul₀ hr.ne', zero_add] using
      (moll_rescale (μ := μ) F p r 0 (r⁻¹ • x))
  rw [heq]
  have hconv : ContDiff ℝ 2 (p ⋆[lsmul ℝ ℝ, μ] G) :=
    hc.contDiff_convolution_left _ (n := 2) hp hG
  exact hconv.comp (contDiff_id.const_smul r⁻¹)

/-- Subtract an affine function before differentiating the convolution.
A unit-mass kernel preserves the linear part, with no moment or symmetry
assumption on the kernel. -/
private theorem moll_bdd_affine_sub {H : X → X} {p : X → ℝ} {B : ℝ}
    (hH : Measurable H) (hB : ∀ z, ‖H z‖ ≤ B)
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
    have hhy : Integrable (fun z => p z • H (y-z)) μ :=
      (hp.continuous.integrable_of_hasCompactSupport hcp).smul_bdd B
        (hH.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
        (Eventually.of_forall fun _ => hB _)
    have hc := hi (fun _ => c) continuous_const
    have hdy := hi (fun _ => D y) continuous_const
    have hd := hi D D.continuous
    rw [hswap, hswap]
    unfold R d
    simp only [map_sub, smul_sub]
    rw [integral_sub (hhy.sub' hc) (hdy.sub' hd), integral_sub hhy hc,
      integral_sub hdy hd, integral_smul_const, integral_smul_const, hm, one_smul, one_smul]
  have hHl : LocallyIntegrable H μ := loc_int_bdd hH hB
  have hcl : LocallyIntegrable (fun _ : X => c) μ := continuous_const.locallyIntegrable
  have hr : LocallyIntegrable R μ := (hHl.sub hcl).sub D.continuous.locallyIntegrable
  have h1 : HasFDerivAt (J R) (fderiv ℝ (J H) 0 - D) 0 := by
    rw [he]
    have hd : HasFDerivAt (J H) (fderiv ℝ (J H) 0) 0 :=
      (kernel_deriv_loc (μ := μ) hHl hp hs).differentiableAt.hasFDerivAt
    exact (hd.sub_const c).sub (D.hasFDerivAt.sub_const d)
  exact h1.unique (kernel_deriv_loc (μ := μ) hr hp hs)

/-- At a differentiability point the first-order error is uniform on the
scaled support of the kernel derivative. -/
private theorem moll_within_bound {F : X → X} {p : X → ℝ} {x : X} {S : Set X}
    {D : X →L[ℝ] X} (hS : ∀ᵐ y ∂μ, y ∈ S) (hd : HasFDerivWithinAt F D S x) (hp : ContDiff ℝ 2 p)
    (hs : support p ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖∫ z, (fderiv ℝ p (-z)).smulRight
        (F (x + r • z) - F x - (r • D) z) ∂μ‖ ≤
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
  have hlin := hd.isLittleO.def hε
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hlin
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const (ε * r))
  filter_upwards [ae_affine_smul hS x hr.1.ne'] with z hmz
  rw [ContinuousLinearMap.norm_smulRight_apply]
  by_cases hz : fderiv ℝ p (-z) = 0
  · rw [hz, norm_zero, zero_mul, zero_mul]
  have hz' : ‖z‖ ≤ 1 := by
    simpa only [mem_closedBall_zero_iff, norm_neg] using hsupport (show -z ∈ support _ from hz)
  have hrz : ‖r • z‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le hz'
  have hzb : x + r • z ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hrz.trans_lt hr.2
  have herr : ‖F (x + r • z) - F x - D ((x + r • z) - x)‖ ≤ ε * ‖(x + r • z) - x‖ :=
    hball ⟨hzb, hmz⟩
  rw [add_sub_cancel_left, map_smul] at herr
  exact mul_le_mul_of_nonneg_left
    (herr.trans (mul_le_mul_of_nonneg_left hrz hε.le)) (norm_nonneg _)


/-- Approximate identities recover values at relative continuity points of
a bounded measurable field on a conull set. -/
theorem moll_value_within {F : X → X} {S : Set X} {x : X} {p : X → ℝ} {B : ℝ}
    (hmF : Measurable F) (hb : ∀ y, ‖F y‖ ≤ B) (hS : ∀ᵐ y ∂μ, y ∈ S)
    (hc : ContinuousWithinAt F S x) (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) :
    Tendsto (fun r : ℝ => moll μ p F r x) (𝓝[>] 0) (𝓝 (F x)) := by
  have hcp : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans ball_subset_closedBall)
  have hi : Integrable p μ := hp.continuous.integrable_of_hasCompactSupport hcp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨ρ,hρ,hc'⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hi' : Integrable (fun z => p z • F (x - r • z)) μ :=
    hi.smul_bdd B (hmF.comp (continuous_const.sub (continuous_id.const_smul r)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun _ => hb _)
  have heq : moll μ p F r x - F x =
      ∫ z, (p z • F (x - r • z) - p z • F x) ∂μ := by
    rw [integral_sub hi' (hi.smul_const (F x)), integral_smul_const, hm, one_smul]
    rfl
  rw [dist_eq_norm, heq]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε / 2)) ?_) ?_
  · filter_upwards [ae_affine_sub_smul hS x hr.1.ne'] with z hz
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hpos z)]
    by_cases hpz : p z = 0
    · rw [hpz,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hpos z)
    rw [← dist_eq_norm]
    apply (hc' hz _).le
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg hr.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le
      (mem_ball_zero_iff.mp (hs (show z ∈ support p from hpz))).le) hr.2
  · rw [integral_mul_const, hm, one_mul]
    exact half_lt_self hε

/-- Both values and derivatives converge at a point of differentiability
relative to a conull set. No ambient derivative of the original field is
assumed and the point need not be an interior point of the set. -/
theorem moll_tendsto_within {F : X → X} {S : Set X} {x : X} {D : X →L[ℝ] X}
    {p : X → ℝ} {B : ℝ} (hmF : Measurable F) (hb : ∀ y, ‖F y‖ ≤ B)
    (hS : ∀ᵐ y ∂μ, y ∈ S) (hd : HasFDerivWithinAt F D S x)
    (hp : ContDiff ℝ 2 p) (hs : support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) :
    Tendsto (fun r : ℝ => moll μ p F r x) (𝓝[>] 0) (𝓝 (F x)) ∧
    Tendsto (fun r : ℝ => fderiv ℝ (moll μ p F r) x) (𝓝[>] 0) (𝓝 D) := by
  refine ⟨moll_value_within hmF hb hS hd.continuousWithinAt hp hs hpos hm, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := ∫ z, ‖fderiv ℝ p (-z)‖ ∂μ
  obtain ⟨a,ha,haε⟩ := exists_pos_mul_lt hε M
  filter_upwards [moll_within_bound hS hd hp hs ha, self_mem_nhdsWithin] with r hbound hr
  have hr' : 0 < r := hr
  let H := fun z => F (x + r • z)
  have hH : Measurable H := hmF.comp (continuous_const.add (continuous_id.const_smul r)).measurable
  let L := fderiv ℝ (fun y : X => ∫ z, p (y-z) • H z ∂μ) 0
  have hstep : ‖L - r • D‖ ≤ M * (a * r) := by
    rw [show L - r • D = _ from moll_bdd_affine_sub hH (fun _ => hb _) hp hs hm (F x) (r • D)]
    exact hbound
  have hsm := moll_contDiff_bdd (μ := μ) hmF hb hp hs hr'
  have ha' : HasFDerivAt (fun y : X => x + r • y)
      (r • ContinuousLinearMap.id ℝ X) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : X)).const_smul r).const_add x
  have hg := (hsm.differentiable (by norm_num) (x + r • (0 : X))).hasFDerivAt
  have heq : moll μ p F r ∘ (fun y : X => x + r • y) =
      (fun y : X => ∫ z, p (y - z) • H z ∂μ) :=
    funext (moll_rescale F p r x)
  have hcalc : r⁻¹ • L = fderiv ℝ (moll μ p F r) x := by
    unfold L
    rw [← heq, (hg.comp 0 ha').fderiv, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, inv_smul_smul₀ hr'.ne', smul_zero, add_zero]
  rw [← hcalc, dist_eq_norm, show r⁻¹ • L - D = r⁻¹ • (L - r • D) by
    rw [smul_sub, inv_smul_smul₀ hr'.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),
    inv_mul_lt_iff₀ hr']
  exact hstep.trans_lt (by rw [← mul_assoc, mul_comm r]; exact mul_lt_mul_of_pos_right haε hr')

end Crossing.Contact
end
