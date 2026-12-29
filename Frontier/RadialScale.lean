module

public import Frontier.RadialDerivative

@[expose] public section

/-! The derivative of a radial average of a curl-free Lipschitz field
depends only on its divergence on the weighted ball. The estimate
subtracts an arbitrary constant before taking absolute values. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


theorem radial_scale_identity (hV : LipschitzWith L V) (hp : ContDiff ℝ 1 b)
    (hs : HasCompactSupport b) (hb : RadialDeriv b) (y e : X) (ht : t ≠ 0)
    (hS : ∀ᵐ z ∂μ, b z ≠ 0 → (fderiv ℝ V (y + t • z)).toLinearMap.IsSymmetric) :
    HasDerivAt (radialPair μ b V y e)
      (∫ z, traceDiv V (y + t • z) * (b z * inner ℝ z e) ∂μ) t := by
  let W := fun z : X => V (y + t • z)
  have hW : LipschitzWith (L * ‖t‖₊) W := by
    refine hV.comp (LipschitzWith.of_dist_le_mul fun z a => ?_)
    rw [dist_add_left,dist_smul₀]
    exact le_rfl
  have hD : ∀ᵐ z ∂μ, fderiv ℝ W z = t • fderiv ℝ V (y + t • z) := by
    filter_upwards [ae_affine_smul (S := {x | DifferentiableAt ℝ V x})
      hV.ae_differentiableAt y ht] with z hz
    change DifferentiableAt ℝ V (y + t • z) at hz
    have h₀ := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add y
    have h₁ := hz.hasFDerivAt.comp z h₀
    change fderiv ℝ (V ∘ fun a => y + t • a) z = _
    refine h₁.fderiv.trans ?_
    ext a
    simp
  have hsym : ∀ᵐ z ∂μ, b z ≠ 0 → (fderiv ℝ W z).toLinearMap.IsSymmetric := by
    filter_upwards [hD,hS] with z hz hs'
    intro hn a c
    rw [hz]
    change inner ℝ (t • fderiv ℝ V (y + t • z) a) c =
      inner ℝ a (t • fderiv ℝ V (y + t • z) c)
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg (t * ·) (hs' hn a c)
  have hi := radial_ibp hW hp hs hb hsym e
  have hd := (radial_pair_derivative (μ := μ) hV hp.continuous hs y e ht).2
  suffices (∫ z, inner ℝ (fderiv ℝ V (y + t • z) z) e * b z ∂μ) =
      ∫ z, traceDiv V (y + t • z) * (b z * inner ℝ z e) ∂μ by
    rw [← this]
    exact hd
  apply mul_left_cancel₀ ht
  rw [← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hD] with z hz
    rw [hz,smul_apply,real_inner_smul_left,mul_assoc]
  apply integral_congr_ae
  filter_upwards [hD] with z hz
  have htr : traceDiv W z = t * traceDiv V (y + t • z) := by
    rw [traceDiv,hz]
    change LinearMap.trace ℝ X (t • (fderiv ℝ V (y + t • z)).toLinearMap) = _
    rw [map_smul,smul_eq_mul,traceDiv]
  rw [htr,mul_assoc]

/-- Isotropic smoothing kernel. No normalization constant is hidden
in any subsequent estimate. -/
structure RadialUnit (μ : Measure X) (b : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  support : Function.support b ⊆ ball 0 1
  nonneg : ∀ x, 0 ≤ b x
  mass : ∫ z, b z ∂μ = 1
  even : ∀ x, b (-x) = b x
  radial : RadialDeriv b

omit [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem RadialUnit.compact (hb : RadialUnit μ b) : HasCompactSupport b :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (hb.support.trans ball_subset_closedBall)

theorem RadialUnit.centered (hb : RadialUnit μ b) (e : X) :
    (∫ z, b z * inner ℝ z e ∂μ) = 0 := by
  have h := integral_neg_eq_self (fun z : X => b z * inner ℝ z e) μ
  simp only [hb.even,inner_neg_left,mul_neg,integral_neg] at h
  linarith

end Crossing.Contact
end
