module

public import Frontier.TubeMoll

@[expose] public section

/-! A divergence identity for compactly supported, locally Lipschitz
fields. Differentiate the translation-invariant integral in every
direction, obtaining a vanishing operator integral before taking traces. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {μ : Measure T} [μ.IsAddHaarMeasure] {Y : T → T} {R : ℝ}

/-- The full derivative, not just its trace, has zero integral. -/
theorem rank_fderiv_integral (hY : LocallyLipschitz Y) (h0 : ∀ x, R ≤ ‖x‖ → Y x = 0) :
    Integrable (fderiv ℝ Y) μ ∧ (∫ x, fderiv ℝ Y x ∂μ) = 0 := by
  let S := closedBall (0 : T) (R+1)
  let B := closedBall (0 : T) (R+2)
  obtain ⟨L,hL⟩ := hY.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (R+2))
  let bound := S.indicator (fun _ => (L : ℝ))
  have hi : Integrable bound μ := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hs : HasCompactSupport Y := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) (by
      intro x hx
      rw [mem_closedBall_zero_iff]
      exact (lt_of_not_ge fun h => hx (h0 x h)).le)
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ Y x := by
    filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx
    by_cases h : ‖x‖ < R+2
    · have hb : x ∈ ball (0 : T) (R+2) := mem_ball_zero_iff.mpr h
      exact (hx (ball_subset_closedBall hb)).differentiableAt
        (closedBall_mem_nhds_of_mem hb)
    have he : Y =ᶠ[𝓝 x] (fun _ => 0) :=
      (continuous_norm.continuousAt.eventually (Ioi_mem_nhds (show R < ‖x‖ by linarith))).mono
        fun z hz => h0 z (le_of_lt hz)
    exact (differentiableAt_const _).congr_of_eventuallyEq he
  let F := fun a x => Y (x+a)
  have hdiff : ∀ᵐ x ∂μ, HasFDerivAt (fun a => F a x) (fderiv ℝ Y x) (0:T) := by
    filter_upwards [hd] with x hx
    have hg : HasFDerivAt (fun a => x+a) (ContinuousLinearMap.id ℝ T) (0:T) :=
      (hasFDerivAt_id (𝕜 := ℝ) (0:T)).const_add x
    have hu := (show DifferentiableAt ℝ Y (x+0) by simpa using hx).hasFDerivAt.comp 0 hg
    rw [add_zero,ContinuousLinearMap.comp_id] at hu
    exact hu
  have hdom (x a : T) (ha : a ∈ ball (0:T) 1) :
      ‖F a x - F 0 x‖ ≤ bound x * ‖a-0‖ := by
    have ha' := mem_ball_zero_iff.mp ha
    simp only [F,add_zero,sub_zero]
    by_cases hx : x ∈ S
    · have hx' := mem_closedBall_zero_iff.mp hx
      have h₁ : x ∈ B := mem_closedBall_zero_iff.mpr (by linarith)
      have h₂ : x+a ∈ B := mem_closedBall_zero_iff.mpr
        ((norm_add_le _ _).trans (by linarith))
      rw [show bound x = (L : ℝ) from indicator_of_mem hx _,← dist_eq_norm]
      simpa only [dist_eq_norm,add_sub_cancel_left] using hL.dist_le_mul _ h₂ _ h₁
    have hx' : R+1 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
    have hy : R ≤ ‖x+a‖ := by linarith [norm_sub_le (x+a) a,show ‖x+a-a‖ = ‖x‖ by simp]
    rw [h0 _ hy,h0 x (by linarith),show bound x = 0 from indicator_of_notMem hx _]
    simp
  have hF0 : Integrable (F 0) μ := by
    simpa only [F,add_zero] using hY.continuous.integrable_of_hasCompactSupport (μ := μ) hs
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (x₀ := (0:T))
    (bound := bound) (s := ball (0:T) 1) (ball_mem_nhds _ one_pos)
    (fun a _ => (hY.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    hF0 (measurable_fderiv ℝ Y).aestronglyMeasurable
    (Eventually.of_forall hdom) hi hdiff
  have heq : (fun a => ∫ x, F a x ∂μ) = fun _ => ∫ x, Y x ∂μ :=
    funext fun a => integral_add_right_eq_self Y a
  have ha := h.2
  rw [heq] at ha
  exact ⟨h.1,ha.unique (hasFDerivAt_const _ _)⟩

theorem rank_trace_integral (hY : LocallyLipschitz Y) (h0 : ∀ x, R ≤ ‖x‖ → Y x = 0) :
    Integrable (traceDiv Y) μ ∧ (∫ x, traceDiv Y x ∂μ) = 0 := by
  let tr : (T →L[ℝ] T) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ T).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  obtain ⟨hi,h⟩ := rank_fderiv_integral (μ := μ) hY h0
  refine ⟨tr.integrable_comp hi,?_⟩
  change (∫ x, tr (fderiv ℝ Y x) ∂μ) = 0
  rw [tr.integral_comp_comm hi,h,map_zero]

theorem rank_trace_ball (hY : LocallyLipschitz Y) (h0 : ∀ x, R ≤ ‖x‖ → Y x = 0)
    (hr : 0 < R) : (∫ x in ball 0 R, traceDiv Y x ∂μ) = 0 := by
  have he : ball (0:T) R =ᵐ[μ] closedBall 0 R := by
    have hz : ∀ᵐ x ∂μ, x ∉ sphere (0:T) R := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using addHaar_sphere_of_ne_zero μ (0:T) hr.ne'
    filter_upwards [hz] with x hx
    change dist x 0 ≠ R at hx
    rw [mem_ball,mem_closedBall]
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hx))
  rw [setIntegral_congr_set he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (rank_trace_integral hY h0).2
  intro x hx
  have hn : R < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
  have heq : Y =ᶠ[𝓝 x] (fun _ => 0) :=
    (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hn)).mono fun z hz => h0 z (le_of_lt hz)
  rw [traceDiv,heq.fderiv_eq,fderiv_const_apply]
  exact map_zero _

end Crossing.Contact
end
