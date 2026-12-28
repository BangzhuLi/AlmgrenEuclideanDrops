import Frontier.CapBlending
import Frontier.DirectionParts
import Mathlib.Analysis.Calculus.MeanValue

/-! A radial test with derivative confined to an outer shell. The
estimate for the complement uses only the vanishing of the full
directional integral and is valid even for unbounded sets. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E A : Set (Model.X n)} {x v : Model.X n}
    {r s t c h : ℝ}

variable {f : Model.X n → ℝ}

theorem small_ball_mask (x : Model.X n) (ht : 0 < t) (hh : 0 < h) :
    ∃ f : Model.X n → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ (∀ y ∈ closedBall x t, f y = 1) ∧
      (∀ y ∉ closedBall x (t+h), f y = 0) ∧
      ∀ y, ‖fderiv ℝ f y‖ ≤ (closedBall x (t+h) \ closedBall x t).indicator
        (fun _ => 2/h) y := by
  obtain ⟨ψ,hψ,hv,hd,hleft,hright⟩ := exists_capCutoff hh
  let d := fun y : Model.X n => dist y x - t
  let f := fun y => 1 - ψ (d y)
  have hb (y) : 0 ≤ f y ∧ f y ≤ 1 :=
    ⟨sub_nonneg.mpr (hv _).2,sub_le_self _ (hv _).1⟩
  have h1 (y) (hy : y ∈ closedBall x t) : f y = 1 := by
    unfold f d
    rw [(hleft _ (sub_nonpos.mpr (mem_closedBall.mp hy))).1,sub_zero]
  have h0 (y) (hy : y ∉ closedBall x (t+h)) : f y = 0 := by
    have hy' := lt_of_not_ge (mt mem_closedBall.mpr hy)
    unfold f
    rw [(hright _ (show h ≤ d y by unfold d; linarith)).1,sub_self]
  have hc : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = x
    · subst y
      refine (show ContDiffAt ℝ 1 (fun _ : Model.X n => (1:ℝ)) x from contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds x ht] with z hz
      exact h1 z hz
    have hdx : ContDiffAt ℝ 1 (fun z => dist z x) y :=
      contDiffAt_id.dist ℝ contDiffAt_const hy
    exact contDiffAt_const.sub (hψ.contDiffAt.comp y (hdx.sub contDiffAt_const))
  refine ⟨f,hc,HasCompactSupport.intro (isCompact_closedBall x (t+h)) h0,hb,h1,h0,?_⟩
  let C : ℝ≥0 := ⟨2/h,by positivity⟩
  have hL : LipschitzWith C ψ := by
    apply lipschitzWith_of_nnnorm_deriv_le (hψ.differentiable one_ne_zero)
    intro u
    change ‖deriv ψ u‖ ≤ 2/h
    rw [Real.norm_eq_abs,abs_of_nonneg (hd u).1]
    exact (hd u).2
  have hLf : LipschitzWith C f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    unfold f
    rw [dist_sub_left]
    refine (hL.dist_le_mul (d y) (d z)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    unfold d
    rw [dist_sub_right]
    exact dist_dist_dist_le_left y z x
  intro y
  by_cases hy : y ∈ closedBall x (t+h) \ closedBall x t
  · rw [indicator_of_mem hy]
    exact norm_fderiv_le_of_lipschitz ℝ hLf
  rw [indicator_of_notMem hy]
  have he : fderiv ℝ f y = 0 := by
    by_cases hyt : y ∈ closedBall x t
    · have hm : IsLocalMax f y := by
        filter_upwards with z
        rw [h1 y hyt]
        exact (hb z).2
      exact hm.fderiv_eq_zero
    have hm : IsLocalMin f y := by
      filter_upwards with z
      rw [h0 y (fun h => hy ⟨h,hyt⟩)]
      exact (hb z).1
    exact hm.fderiv_eq_zero
  rw [he,norm_zero]

theorem compact_directional_integral_zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Model.X n) : (∫ y, fderiv ℝ f y v) = 0 := by
  obtain ⟨_,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf one_ne_zero
  have hone : LipschitzWith 0 (fun _ : Model.X n => (1:ℝ)) := LipschitzWith.const _
  have h := hone.integral_lineDeriv_mul_eq (μ := volume) hl hc (-v)
  have h₁ (y : Model.X n) : lineDeriv ℝ (fun _ : Model.X n => (1:ℝ)) y (-v) = 0 := by
    rw [(differentiableAt_const (𝕜 := ℝ) (1:ℝ)).lineDeriv_eq_fderiv]
    simp
  have h₂ (y) : lineDeriv ℝ f y v = fderiv ℝ f y v :=
    (hf.differentiable one_ne_zero y).lineDeriv_eq_fderiv
  simpa only [h₁,zero_mul,integral_zero,neg_neg,h₂,mul_one] using h.symm

theorem small_ball_directional_bound (he : MeasurableSet E)
    (hA : A ∈ ({E,Eᶜ} : Set (Set (Model.X n))))
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hv : ‖v‖ = 1)
    (hd : ∀ y, ‖fderiv ℝ f y‖ ≤ (closedBall x (t+h) \ closedBall x t).indicator
      (fun _ => 2/h) y) :
    (∫ y in E, fderiv ℝ f y v) ≤
      volume.real (A ∩ (closedBall x (t+h) \ closedBall x t)) * (2/h) := by
  let D := closedBall x (t+h) \ closedBall x t
  let W := fun y => fderiv ℝ f y v
  have hD : MeasurableSet D := measurableSet_closedBall.diff measurableSet_closedBall
  have hi : Integrable W volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hle : (∫ y in E, W y) ≤ ‖∫ y in A, W y‖ := by
    simp only [mem_insert_iff,mem_singleton_iff] at hA
    rcases hA with rfl|rfl
    · exact le_abs_self _
    rw [setIntegral_compl he hi,show (∫ y, W y) = 0 from compact_directional_integral_zero hf hc v,
      zero_sub,norm_neg]
    exact le_abs_self _
  have hgi : Integrable (D.indicator (fun _ => 2/h)) volume :=
    (integrable_indicator_iff hD).mpr
      (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne)
  refine hle.trans ((norm_integral_le_integral_norm _).trans ?_)
  refine (integral_mono hi.norm.integrableOn hgi.integrableOn (fun y => ?_)).trans_eq ?_
  · exact ((fderiv ℝ f y).le_opNorm v).trans (by rw [hv,mul_one]; exact hd y)
  rw [setIntegral_indicator hD,setIntegral_const,smul_eq_mul]

end Crossing.Contact
end
