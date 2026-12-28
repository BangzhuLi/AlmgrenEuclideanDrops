import Frontier.BVShiftTest
import Frontier.IndicatorGradient

/-! Directional test estimate at a prescribed normal. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {φ : Model.X n → ℝ}

def ballTilt (E : Set (Model.X n)) (x w : Model.X n) (R : ℝ) : ℝ :=
  ∫ y in closedBall x R, ‖outerNormal E y - w‖ ∂perimeterMeasure E

theorem shifted_test_normal (hn : 1 ≤ n) (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hb : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    {x w : Model.X n} {r R : ℝ} (hz : ∀ y ∉ ball x r, φ y = 0)
    (v : Model.X n) (hv : ‖v‖ ≤ 1) (hw : inner ℝ v w ≤ 0)
    (a : ℝ) (ha : 0 < a) (hR : r + a < R) :
    (∫ x in E, φ (x+a • v)) - (∫ x in E, φ x) ≤ a * ballTilt E x w R := by
  let g (s : ℝ) := ∫ x in E, φ (x+s • v)
  let g' (s : ℝ) := ∫ x in E, fderiv ℝ φ (x+s • v) v
  have hd (t : ℝ) : HasDerivAt g (g' t) t := shifted_test_derivative hE hf hs v t
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let P := ballTilt E x w R
  have hN := isPerimeterNormal_outerNormal hn he hE
  let μ := perimeterMeasure E
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  have hI : Integrable (outerNormal E) μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' hN.measurable.aestronglyMeasurable
      (hN.unit.mono fun _ hy => hy.le)
  have hbd (t : ℝ) (ht : t ∈ Ico 0 a) : g' t ≤ P := by
    let ψ (x : Model.X n) := φ (x+t • v)
    have hψ : ContDiff ℝ 1 ψ := hf.comp (contDiff_id.add contDiff_const)
    have hcψ : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.addRight (t • v))
    have hdz (y : Model.X n) : fderiv ℝ ψ y v = fderiv ℝ φ (y+t • v) v := by
      have h₁ := (hf.differentiable one_ne_zero (y+t • v)).hasFDerivAt
      have h₂ := (hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • v)
      rw [show fderiv ℝ ψ y = _ from (h₁.comp y h₂).fderiv]
      rfl
    have heq := indicatorGradient_test hn he hE hψ hcψ v
    simp only [inner_neg_right, mul_neg, integral_neg, neg_inj, hdz] at heq
    change (∫ y in E, fderiv ℝ φ (y+t • v) v) ≤ _
    rw [← heq]
    let F := fun y => ψ y * inner ℝ v (outerNormal E y)
    have hF : Integrable F μ := by
      refine (integrable_const (μ := μ) (1:ℝ)).mono'
        (hψ.continuous.aestronglyMeasurable.mul
          (((show Continuous (fun z : Model.X n => inner ℝ v z) from
            continuous_const.inner continuous_id).measurable.comp hN.measurable).aestronglyMeasurable)) ?_
      filter_upwards [hN.unit] with y hy
      change ‖ψ y * inner ℝ v (outerNormal E y)‖ ≤ 1
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ψ y from (hb _).1)]
      have hle := norm_inner_le_norm (𝕜 := ℝ) v (outerNormal E y)
      rw [hy,mul_one] at hle
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb _).2).trans (hle.trans hv)
    have hzF (y) (hy : y ∉ closedBall x R) : F y = 0 := by
      have hd₁ : dist y (y+t • v) ≤ a := by
        rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_right ht.1 hv).trans ht.2.le
      have ho : y+t • v ∉ ball x r := fun hu =>
        hy (mem_closedBall.mpr (by linarith [dist_triangle y (y+t • v) x,mem_ball.mp hu]))
      simp [F,ψ,hz _ ho]
    change (∫ y, F y ∂μ) ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzF]
    apply integral_mono hF.integrableOn (hI.sub (integrable_const w)).norm.integrableOn
    intro y
    have hle := real_inner_le_norm v (outerNormal E y - w)
    rw [inner_sub_right] at hle
    have hh : inner ℝ v (outerNormal E y) ≤ ‖outerNormal E y - w‖ := by
      linarith [mul_le_of_le_one_left (norm_nonneg (outerNormal E y-w)) hv]
    exact (mul_le_mul_of_nonneg_left hh (hb (y+t • v)).1).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb _).2)
  have hcomp (t : ℝ) : HasDerivAt (fun s => g 0 + s * P) P t := by
    simpa using ((hasDerivAt_id' t).mul_const P).const_add (g 0)
  have hle : g a ≤ g 0 + a * P :=
    image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := a)
      (B := fun s => g 0 + s * P) (B' := fun _ => P)
      hc.continuousOn (fun x _ => (hd x).hasDerivWithinAt)
      (by simp) (by fun_prop) (fun x _ => (hcomp x).hasDerivWithinAt)
      (fun y hy => hbd y hy) (right_mem_Icc.mpr ha.le)
  simpa only [g,P,zero_smul,add_zero] using sub_le_iff_le_add'.mpr hle

end Crossing.Contact
end
