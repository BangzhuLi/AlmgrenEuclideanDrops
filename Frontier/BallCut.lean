module

public import Frontier.CapTransfer
public import Frontier.PerimeterLSC
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {A S : Set (Model.X n)} {q : Model.X n}
  {r h L M : ℝ} {w : Model.X n → ℝ} {Z : Model.X n → Model.X n}

/-- A radial C¹ mask, locally constant even on the inner sphere.
The composition is constant near the centre, where distance is not smooth. -/
private theorem ballCut_radial (q : Model.X n) (hr : 0 < r) (hh : 0 < h) :
    ∃ θ : Model.X n → ℝ, ContDiff ℝ 1 θ ∧ (∀ x, θ x ∈ Icc 0 1) ∧
      (∀ x, ‖fderiv ℝ θ x‖ ≤ 4 / h) ∧
      (∀ x ∈ closedBall q r, θ =ᶠ[𝓝 x] fun _ => 0) ∧
      (∀ x ∉ closedBall q (r+h), θ =ᶠ[𝓝 x] fun _ => 1) := by
  obtain ⟨ψ,hp,hv,hd,hleft,hright⟩ := exists_capCutoff (half_pos hh)
  let d := fun y : Model.X n => dist y q - (r + h/4)
  let θ := ψ ∘ d
  have hcd : Continuous d := (continuous_id.dist continuous_const).sub continuous_const
  have h0 (x) (hx : x ∈ closedBall q r) : θ =ᶠ[𝓝 x] fun _ => 0 := by
    have hx' : d x < 0 := by unfold d; linarith [mem_closedBall.mp hx]
    filter_upwards [(hcd.tendsto x).eventually (gt_mem_nhds hx')] with y hy
    exact (hleft _ (le_of_lt hy)).1
  refine ⟨θ,?_,fun x => hv _,?_,h0,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = q
    · exact contDiffAt_const.congr_of_eventuallyEq
        (h0 x (by simp [hx,hr.le]))
    · have hdx : ContDiffAt ℝ 1 (fun y => dist y q) x :=
        contDiffAt_id.dist ℝ contDiffAt_const hx
      exact hp.contDiffAt.comp x (hdx.sub contDiffAt_const)
  · let C : ℝ≥0 := ⟨4/h, by positivity⟩
    have hl : LipschitzWith C ψ := by
      apply lipschitzWith_of_nnnorm_deriv_le (hp.differentiable one_ne_zero)
      intro x
      change ‖deriv ψ x‖ ≤ 4/h
      rw [Real.norm_eq_abs, abs_of_nonneg (hd x).1]
      exact (hd x).2.trans_eq (by ring)
    have hlθ : LipschitzWith C θ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      refine (hl.dist_le_mul (d x) (d y)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      unfold d
      rw [dist_sub_right]
      exact dist_dist_dist_le_left x y q
    exact fun _ => norm_fderiv_le_of_lipschitz ℝ hlθ
  · intro x hx
    have hx' : h/2 < d x := by
      unfold d
      linarith [lt_of_not_ge (mt mem_closedBall.mpr hx)]
    filter_upwards [(hcd.tendsto x).eventually (lt_mem_nhds hx')] with y hy
    exact (hright _ (le_of_lt hy)).1

private theorem ballCut_mask (hr : 0 < r) (hh : 0 < h)
    (hs : S = closedBall q r ∨ S = (closedBall q r)ᶜ) :
    ∃ w : Model.X n → ℝ, ContDiff ℝ 1 w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x, ‖fderiv ℝ w x‖ ≤ 4 / h) ∧
      ∀ x ∉ closedBall q (r+h) \ closedBall q r,
        w =ᶠ[𝓝 x] fun _ => S.indicator (fun _ => (1:ℝ)) x := by
  obtain ⟨θ,hθ,hv,hd,h0,h1⟩ := ballCut_radial q hr hh
  rcases hs with rfl | rfl
  · refine ⟨fun x => 1 - θ x, contDiff_const.sub hθ, ?_, ?_, ?_⟩
    · intro x
      exact ⟨sub_nonneg.mpr (hv x).2, sub_le_self 1 (hv x).1⟩
    · intro x
      rw [fderiv_const_sub, norm_neg]
      exact hd x
    · intro x hx
      by_cases hx' : x ∈ closedBall q r
      · filter_upwards [h0 x hx'] with y hy
        simp only [hy, sub_zero, indicator_of_mem hx']
      · filter_upwards [h1 x (fun h' => hx ⟨h',hx'⟩)] with y hy
        simp only [hy, sub_self, indicator_of_notMem hx']
  · refine ⟨θ,hθ,hv,hd,?_⟩
    intro x hx
    by_cases hx' : x ∈ closedBall q r
    · rw [indicator_of_notMem (show x ∉ (closedBall q r)ᶜ from fun h' => h' hx')]
      exact h0 x hx'
    · rw [indicator_of_mem (show x ∈ (closedBall q r)ᶜ from hx')]
      exact h1 x (fun h' => hx ⟨h',hx'⟩)

private theorem ballCut_test (hZ : Model.test Z univ) (hw : ContDiff ℝ 1 w)
    (hv : ∀ x, w x ∈ Icc 0 1) : Model.test (w • Z) univ := by
  refine ⟨hw.smul hZ.1, hZ.2.1.smul_left, subset_univ _, ?_⟩
  intro x
  change ‖w x • Z x‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv x).1]
  exact (mul_le_of_le_one_right (hv x).1 (hZ.2.2.2 x)).trans (hv x).2

private theorem ballCut_div (hZ : Model.test Z univ) (hw : ContDiff ℝ 1 w)
    (x : Model.X n) : Model.divField (w • Z) x =
      w x * Model.divField Z x + fderiv ℝ w x (Z x) := by
  have hd := ((hw.differentiable one_ne_zero) x).hasFDerivAt.smul
    ((hZ.1.differentiable one_ne_zero) x).hasFDerivAt
  rw [divField_eq_traceDiv, divField_eq_traceDiv, traceDiv, traceDiv, hd.fderiv]
  change LinearMap.trace ℝ (Model.X n) (w x • (fderiv ℝ Z x).toLinearMap +
    (fderiv ℝ w x).toLinearMap.smulRight (Z x)) = _
  rw [map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight]
  rfl

/-- Pointwise error. Both the retained and the deleted part of a ball
use exactly the same estimate. -/
private theorem ballCut_estimate (hZ : Model.test Z univ) (hw : ContDiff ℝ 1 w)
    (hv : ∀ x, w x ∈ Icc 0 1) (hd : ∀ x, ‖fderiv ℝ w x‖ ≤ 4 / h)
    (ho : ∀ x ∉ closedBall q (r+h) \ closedBall q r,
      w =ᶠ[𝓝 x] fun _ => S.indicator (fun _ => (1:ℝ)) x)
    (hm : ∀ x ∈ closedBall q (r+h), ‖Model.divField Z x‖ ≤ 1 / h)
    (x : Model.X n) :
    S.indicator (Model.divField Z) x ≤ Model.divField (w • Z) x +
      (closedBall q (r+h) \ closedBall q r).indicator (fun _ => 5 / h) x := by
  let a := S.indicator (fun _ => (1:ℝ)) x
  have ha : a ∈ Icc (0:ℝ) 1 := by by_cases hx : x ∈ S <;> simp [a, hx]
  have he : S.indicator (Model.divField Z) x = a * Model.divField Z x := by
    by_cases hx : x ∈ S <;> simp [a, hx]
  rw [he, ballCut_div hZ hw]
  by_cases hx : x ∈ closedBall q (r+h) \ closedBall q r
  · rw [indicator_of_mem hx]
    have hcoef : |a - w x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [ha.1, ha.2, (hv x).1, (hv x).2]
    have hdiv : (a - w x) * Model.divField Z x ≤ 1 / h := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ← Real.norm_eq_abs (Model.divField Z x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (hm x hx.1)
    have hgrad : -(4 / h) ≤ fderiv ℝ w x (Z x) := by
      apply (abs_le.mp _).1
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ w x).le_opNorm (Z x)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hZ.2.2.2 x)).trans (hd x))
    simp only [div_eq_mul_inv] at hdiv hgrad ⊢
    linarith only [hdiv,hgrad]
  · have hc : w =ᶠ[𝓝 x] fun _ => a := ho x hx
    have hg : fderiv ℝ w x = 0 := by
      rw [hc.fderiv_eq]
      exact (hasFDerivAt_const a x (𝕜 := ℝ)).fderiv
    rw [indicator_of_notMem hx, hc.self_of_nhds, hg]
    simp

private theorem ballCut_integral (hA : Model.finitePerimeter A) (hZ : Model.test Z univ)
    (hr : 0 < r) (hh : 0 < h)
    (hm : ∀ x ∈ closedBall q (r+h), ‖Model.divField Z x‖ ≤ 1 / h)
    (hv : (volume (A ∩ (closedBall q (r+h) \ closedBall q r))).toReal ≤ L*h)
    (hs : S = closedBall q r ∨ S = (closedBall q r)ᶜ) :
    (∫ x in A ∩ S, Model.divField Z x) ≤ (Model.perimeter A).toReal + 5*L := by
  let D := closedBall q (r+h) \ closedBall q r
  have hD : MeasurableSet D := measurableSet_closedBall.diff measurableSet_closedBall
  have hS : MeasurableSet S := by
    rcases hs with rfl | rfl
    · exact measurableSet_closedBall
    · exact measurableSet_closedBall.compl
  obtain ⟨w,hw,hv',hd,ho⟩ := ballCut_mask hr hh hs
  have hW := ballCut_test hZ hw hv'
  have hp : (∫ x in A, Model.divField (w • Z) x) ≤ (Model.perimeter A).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hA.2.ne).mp
      (le_iSup_of_le (w • Z) (le_iSup_of_le hW le_rfl))
  have hi : IntegrableOn (fun _ => 5 / h) D volume :=
    integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hi' : Integrable (D.indicator (fun _ => 5 / h)) (volume.restrict A) :=
    (hi.integrable_indicator hD).integrableOn
  have hj : Integrable (Model.divField (w • Z)) (volume.restrict A) :=
    (integrable_divField_test hW).integrableOn
  rw [← setIntegral_indicator hS]
  calc
    _ ≤ ∫ x in A, Model.divField (w • Z) x + D.indicator (fun _ => 5/h) x :=
      integral_mono ((integrable_divField_test hZ).indicator hS).integrableOn
        (hj.add hi') (ballCut_estimate hZ hw hv' hd ho hm)
    _ = (∫ x in A, Model.divField (w • Z) x) + (volume (A ∩ D)).toReal * (5 / h) := by
      rw [integral_add hj hi', setIntegral_indicator hD, setIntegral_const, Measure.real, smul_eq_mul]
    _ ≤ _ := by
      apply add_le_add hp
      refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 5 / h)).trans_eq ?_
      field_simp

/-- For each individual test choose h after bounding its divergence. This
keeps the extra perimeter independent of the test, even for unbounded A. -/
private theorem ballCut_one_side (hA : Model.finitePerimeter A) (hr : 0 < r) (hL : 0 ≤ L)
    (hvol : ∃ ε > 0, ∀ h > 0, h ≤ ε →
      (volume (A ∩ (closedBall q (r+h) \ closedBall q r))).toReal ≤ L*h)
    (hs : S = closedBall q r ∨ S = (closedBall q r)ᶜ) :
    Model.finitePerimeter (A ∩ S) ∧
    (Model.perimeter (A ∩ S)).toReal ≤ (Model.perimeter A).toReal + 5*L := by
  obtain ⟨ε,hε,hv⟩ := hvol
  have hp : Model.perimeter (A ∩ S) ≤ ENNReal.ofReal ((Model.perimeter A).toReal + 5*L) := by
    unfold Model.perimeter Model.perimeterIn
    refine iSup_le fun Z => iSup_le fun hZ => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨M,hM⟩ := (isCompact_closedBall q (r+1)).exists_bound_of_continuousOn
      (continuous_test_div hZ).continuousOn
    let C := max M 1
    have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
    let h := min ε (min 1 (1/C))
    have hh : 0 < h := by unfold h; positivity
    have hle : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hle' : h ≤ 1/C := (min_le_right _ _).trans (min_le_right _ _)
    have hm (x) (hx : x ∈ closedBall q (r+h)) : ‖Model.divField Z x‖ ≤ 1 / h := by
      refine (hM x (closedBall_subset_closedBall (add_le_add_right hle _) hx)).trans ?_
      exact (le_max_left M 1).trans ((le_div_iff₀ hh).mpr
        (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hle'))
    exact ballCut_integral hA hZ hr hh hm (hv h hh (min_le_left _ _)) hs
  have hS : MeasurableSet S := by
    rcases hs with rfl | rfl
    · exact measurableSet_closedBall
    · exact measurableSet_closedBall.compl
  refine ⟨⟨hA.1.inter hS, hp.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- A one-sided outer shell volume bound controls the perimeter of both
truncation and excision by the same ball. No finite-volume assumption on
A and no restriction on the ambient dimension are required. -/
theorem ballCut (hA : Model.finitePerimeter A) (hr : 0 < r) (hL : 0 ≤ L)
    (hvol : ∃ ε > 0, ∀ h > 0, h ≤ ε →
      (volume (A ∩ (closedBall q (r+h) \ closedBall q r))).toReal ≤ L*h) :
    (Model.finitePerimeter (A ∩ closedBall q r) ∧
      (Model.perimeter (A ∩ closedBall q r)).toReal ≤ (Model.perimeter A).toReal + 5*L) ∧
    (Model.finitePerimeter (A \ closedBall q r) ∧
      (Model.perimeter (A \ closedBall q r)).toReal ≤ (Model.perimeter A).toReal + 5*L) := by
  rw [Set.sdiff_eq A]
  exact ⟨ballCut_one_side hA hr hL hvol (.inl rfl), ballCut_one_side hA hr hL hvol (.inr rfl)⟩

end Crossing.Contact
end
