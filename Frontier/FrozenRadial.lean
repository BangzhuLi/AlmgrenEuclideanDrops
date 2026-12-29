module

public import Frontier.RadialVector

@[expose] public section

/-! Transfer the radial mean error to a fixed symmetric square-root
coordinate system. The Jacobian is used only to pull back null sets. -/
open Set Filter MeasureTheory Metric LiMath.Analysis MeasureTheory.Measure
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


variable {R A : X →L[ℝ] X}

/-- A scaled ellipsoidal smoothing in the original variables. -/
def frozenMean (μ : Measure X) (b : X → ℝ) (R : X →L[ℝ] X)
    (V : X → X) (t : ℝ) (y : X) := ∫ z, b z • V (y + t • R z) ∂μ

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem frozen_trace_change (hR : R.toLinearMap.IsSymmetric) (hA : R.comp R = A)
    (y z : X) (hd : DifferentiableAt ℝ V (y + R z))
    (hs : (fderiv ℝ V (y + R z)).toLinearMap.IsSymmetric) :
    let W := fun x : X => R (V (y + R x))
    (fderiv ℝ W z).toLinearMap.IsSymmetric ∧
    traceDiv W z = traceDiv (A ∘ V) (y + R z) := by
  intro W
  let D := fderiv ℝ V (y + R z)
  have h₀ := R.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (R.hasFDerivAt.const_add y))
  have h₁ : fderiv ℝ W z = R.comp (D.comp R) := h₀.fderiv
  have h₂ : fderiv ℝ (A ∘ V) (y + R z) = A.comp D :=
    (A.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
  rw [traceDiv,traceDiv,h₁,h₂,← hA]
  constructor
  · intro u v
    change inner ℝ (R (D (R u))) v = inner ℝ u (R (D (R v)))
    exact (hR _ _).trans ((hs _ _).trans (hR _ _))
  change LinearMap.trace ℝ X ((R.toLinearMap * D.toLinearMap) * R.toLinearMap) =
    LinearMap.trace ℝ X (R.toLinearMap * (R.toLinearMap * D.toLinearMap))
  exact LinearMap.trace_mul_comm ℝ _ _

/-- The estimate is uniform in the condition number in the transformed
norm. The assumptions on the derivative and equation are only a.e. -/
theorem frozen_mean_error (hV : LipschitzWith L V) (hb : RadialUnit μ b)
    (hR : R.toLinearMap.IsSymmetric) (hD : R.det ≠ 0) (hA : R.comp R = A)
    {c M : ℝ} (hM : 0 ≤ M) (y : X) (ht : 0 < t)
    (he : ∀ᵐ x ∂μ, x ∈ closedBall y (‖R‖ * t) →
      (fderiv ℝ V x).toLinearMap.IsSymmetric ∧ |traceDiv (A ∘ V) x - c| ≤ M) :
    ‖R (frozenMean μ b R V t y - V y)‖ ≤ M * t := by
  let W := fun x => R (V (y + R x))
  have hW : LipschitzWith (‖R‖₊ * (L * ‖R‖₊)) W := by
    refine R.lipschitzWith.comp (hV.comp (LipschitzWith.of_dist_le_mul fun x z => ?_))
    rw [dist_add_left]
    exact R.lipschitzWith.dist_le_mul x z
  have hAE : ∀ᵐ z ∂μ, z ∈ ball (0 : X) t →
      (fderiv ℝ W z).toLinearMap.IsSymmetric ∧ |traceDiv W z - c| ≤ M := by
    have hloc := (ContinuousLinearMap.quasiMeasurePreserving μ R hD).ae
      ((measurePreserving_add_left μ y).quasiMeasurePreserving.ae
        ((hV.ae_differentiableAt (μ := μ)).and he))
    filter_upwards [hloc] with z hz
    intro hz'
    have hz₀ : y + R z ∈ closedBall y (‖R‖ * t) := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (mem_ball_zero_iff.mp hz').le (norm_nonneg _))
    obtain ⟨hs,hf⟩ := hz.2 hz₀
    have h := frozen_trace_change hR hA y z hz.1 hs
    exact ⟨h.1,by rw [show traceDiv W z = _ from h.2]; exact hf⟩
  have h := radial_mean_error hW hb hM 0 ht hAE
  have hr : moll μ b W (-t) 0 = R (frozenMean μ b R V t y) := by
    have hi : Integrable (fun z => b z • V (y + t • R z)) μ :=
      (hb.smooth.continuous.smul (hV.continuous.comp
        (continuous_const.add (R.continuous.const_smul t)))).integrable_of_hasCompactSupport
        hb.compact.smul_right
    rw [frozenMean,← R.integral_comp_comm hi]
    simp only [moll, W, neg_smul,sub_neg_eq_add,zero_add,map_smul]
  rw [hr,show W 0 = R (V y) by simp [W],← map_sub] at h
  exact h

end Crossing.Contact
end
