module

public import Frontier.TubeMoll
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! A radial integration by parts for Lipschitz vector fields. The
Jacobian may be defined only almost everywhere. No derivative of the
Jacobian is taken. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


/-- The first derivative of the kernel is parallel to the radius.
The formulation also makes sense at the origin. -/
def RadialDeriv (b : X → ℝ) : Prop :=
  ∀ z d e, fderiv ℝ b z d * inner ℝ z e = fderiv ℝ b z e * inner ℝ z d

private theorem radial_pair_integrable (hV : LipschitzWith L V)
    {ψ : X → ℝ} (hp : Continuous ψ) (hs : HasCompactSupport ψ) (d e : X) :
    Integrable (fun z => inner ℝ (fderiv ℝ V z d) e * ψ z) μ := by
  let T : (X →L[ℝ] X) → ℝ := fun A => inner ℝ (A d) e
  have hT : Continuous T := (continuous_id.clm_apply continuous_const).inner continuous_const
  have hm : Measurable (fun z => inner ℝ (fderiv ℝ V z d) e) :=
    hT.measurable.comp (measurable_fderiv ℝ V)
  have hi := hp.integrable_of_hasCompactSupport (μ := μ) hs
  refine (hi.norm.const_mul ((L : ℝ) * ‖d‖ * ‖e‖)).mono'
    (hm.mul hp.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ V z).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ hV) d) (norm_nonneg _))) (norm_nonneg _)

private theorem radial_pair_ibp (hV : LipschitzWith L V)
    {ψ : X → ℝ} (hp : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (d e : X) :
    (∫ z, inner ℝ (fderiv ℝ V z d) e * ψ z ∂μ) =
      ∫ z, fderiv ℝ ψ z (-d) * inner ℝ (V z) e ∂μ := by
  let Q := innerSL ℝ e
  obtain ⟨_,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hp one_ne_zero
  have h := (Q.lipschitzWith.comp hV).integral_lineDeriv_mul_eq (μ := μ) hL hs d
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hV.ae_differentiableAt (μ := μ)] with z hz
    have hd := Q.hasFDerivAt.comp z hz.hasFDerivAt
    rw [hd.differentiableAt.lineDeriv_eq_fderiv,hd.fderiv,ContinuousLinearMap.comp_apply]
    change _ = inner ℝ e _ * _
    rw [real_inner_comm e]
  apply integral_congr_ae
  filter_upwards with z
  rw [(hp.differentiable one_ne_zero z).lineDeriv_eq_fderiv]
  change _ * inner ℝ e (V z) = _
  rw [real_inner_comm e]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem radial_swap (hp : ContDiff ℝ 1 b) (hb : RadialDeriv b) (z d e : X) :
    fderiv ℝ (fun y => b y * inner ℝ y d) z (-e) =
      fderiv ℝ (fun y => b y * inner ℝ y e) z (-d) := by
  have hv (a : X) : HasFDerivAt (fun y => inner ℝ y a) (innerSL ℝ a) z := by
    have hh : (fun y => inner ℝ y a) = (innerSL ℝ a : X → ℝ) := by
      funext y
      exact real_inner_comm a y
    rw [hh]
    exact (innerSL ℝ a).hasFDerivAt
  rw [fderiv_fun_mul (hp.differentiable one_ne_zero z) (hv d).differentiableAt,
    fderiv_fun_mul (hp.differentiable one_ne_zero z) (hv e).differentiableAt,
    (hv d).fderiv,(hv e).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    map_neg,innerSL_apply_apply]
  linarith only [hb z d e,congrArg (fun a => b z * a) (real_inner_comm d e)]

/-- A curl-free field tested against a radial weight satisfies a
first-moment divergence identity. Symmetry is local on the nonzero set. -/
theorem radial_ibp (hV : LipschitzWith L V) (hp : ContDiff ℝ 1 b)
    (hs : HasCompactSupport b) (hb : RadialDeriv b)
    (hS : ∀ᵐ z ∂μ, b z ≠ 0 → (fderiv ℝ V z).toLinearMap.IsSymmetric)
    (e : X) :
    (∫ z, inner ℝ (fderiv ℝ V z z) e * b z ∂μ) =
      ∫ z, traceDiv V z * (b z * inner ℝ z e) ∂μ := by
  let B := stdOrthonormalBasis ℝ X
  let ψ := fun (d z : X) => b z * inner ℝ z d
  have hψ (d : X) : ContDiff ℝ 1 (ψ d) :=
    hp.mul (contDiff_id.inner ℝ contDiff_const)
  have hk (d : X) : HasCompactSupport (ψ d) := hs.mul_right
  have eq (d : X) : (∫ z, inner ℝ (fderiv ℝ V z e) d * ψ d z ∂μ) =
      ∫ z, inner ℝ (fderiv ℝ V z d) d * ψ e z ∂μ := by
    rw [radial_pair_ibp hV (hψ d) (hk d),radial_pair_ibp hV (hψ e) (hk e)]
    apply integral_congr_ae
    filter_upwards with z
    rw [show fderiv ℝ (ψ d) z (-e) = fderiv ℝ (ψ e) z (-d) from radial_swap hp hb z d e]
  have ht (z : X) : traceDiv V z =
      ∑ i, inner ℝ (fderiv ℝ V z (B i)) (B i) := by
    rw [traceDiv,LinearMap.trace_eq_matrix_trace ℝ B.toBasis]
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,B.coe_toBasis,
      B.coe_toBasis_repr_apply,B.repr_apply_apply]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hl (z : X) (hz : b z ≠ 0 → (fderiv ℝ V z).toLinearMap.IsSymmetric) :
      inner ℝ (fderiv ℝ V z z) e * b z =
        ∑ i, inner ℝ (fderiv ℝ V z e) (B i) * ψ (B i) z := by
    by_cases h : b z = 0
    · simp [h,ψ]
    change inner ℝ ((fderiv ℝ V z).toLinearMap z) e * b z = _
    rw [hz h z e,real_inner_comm,← B.sum_inner_mul_inner _ z,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm z (B i)]
      change inner ℝ (fderiv ℝ V z e) (B i) * inner ℝ z (B i) * b z = _
      unfold ψ
      ring
  refine (integral_congr_ae (hS.mono hl)).trans ?_
  simp_rw [ht,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => radial_pair_integrable hV
      (hψ (B i)).continuous (hk (B i)) e (B i)),
    integral_finsetSum _ (fun i _ => radial_pair_integrable hV
      (hψ e).continuous (hk e) (B i) (B i))]
  exact Finset.sum_congr rfl fun i _ => eq (B i)

end Crossing.Contact
end
