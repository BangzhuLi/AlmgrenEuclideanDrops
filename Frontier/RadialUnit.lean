module

public import Frontier.RadialScale

@[expose] public section

/-! Construction of an even normalized radial kernel from a scalar
bump applied to the squared norm, in every finite dimension. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


theorem exists_radial_unit (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ b : X → ℝ, RadialUnit μ b := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1/2,1,half_pos one_pos,half_lt_self one_pos⟩
  let F := fun z : X => φ (‖z‖ ^ 2)
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hr : ContDiff ℝ ∞ (fun z : X => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hs : ContDiff ℝ ∞ F := hφ.comp hr
  have hp (z : X) : 0 ≤ F z := φ.nonneg
  have hk : Function.support F ⊆ ball 0 1 := by
    intro z hz
    have hh : ‖z‖ ^ 2 ∈ Function.support φ := hz
    rw [φ.support_eq,mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
    rw [mem_ball_zero_iff]
    change ‖z‖ ^ 2 < 1 at hh
    nlinarith [norm_nonneg z]
  have hc : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hk.trans ball_subset_closedBall)
  let c := ∫ z, F z ∂μ
  have h0 : 0 < c := by
    have hi := hs.continuous.integrable_of_hasCompactSupport (μ := μ) hc
    unfold c
    rw [integral_pos_iff_support_of_nonneg hp hi]
    have hn : (0 : X) ∈ Function.support F := by
      change ‖(0 : X)‖ ^ 2 ∈ Function.support φ
      rw [φ.support_eq]
      simp [φ]
    exact (isOpen_ne_fun hs.continuous continuous_const).measure_pos μ ⟨0,hn⟩
  let f : ℝ → ℝ := fun t => φ t / c
  have hf : ContDiff ℝ ∞ f := hφ.div_const c
  refine ⟨fun z => f (‖z‖ ^ 2),hf.comp hr,?_,fun z => div_nonneg (hp z) h0.le,?_,?_,?_⟩
  · exact (show Function.support (fun z => f (‖z‖ ^ 2)) ⊆ Function.support F from
      fun z hz he => hz (by change F z / c = 0; rw [he,zero_div])).trans hk
  · change (∫ z, F z / c ∂μ) = 1
    rw [integral_div]
    exact div_self h0.ne'
  · intro z
    rw [norm_neg]
  intro z d e
  have hd : HasFDerivAt (fun z : X => f (‖z‖ ^ 2))
      (deriv f (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    by
      have h₁ := (hf.differentiable (by simp) (‖z‖ ^ 2)).hasDerivAt
      exact HasDerivAt.comp_hasFDerivAt (h₂ := f) (f := fun a : X => ‖a‖ ^ 2)
        z h₁ (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  rw [hd.fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,two_smul,add_apply]
  ring

end Crossing.Contact
end
