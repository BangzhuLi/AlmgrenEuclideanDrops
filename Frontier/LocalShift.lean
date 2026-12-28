import Frontier.BVShiftTest
import Frontier.PerimeterMeasure

/-! Localized translation estimate. Only positions encountered during
the bounded shift contribute to the right hand side. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {φ : Model.X n → ℝ}

theorem shifted_test_perimeter_local (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    {x : Model.X n} {r R : ℝ} (hz : ∀ y ∉ ball x r, φ y = 0)
    (v : Model.X n) (hv : ‖v‖ ≤ 1) (a : ℝ) (ha : 0 < a) (hR : r + a < R)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ) :
    (∫ x in E, φ (x+a • v)) - (∫ x in E, φ x) ≤ a * μ.real (ball x R) := by
  let g (s : ℝ) := ∫ x in E, φ (x+s • v)
  let g' (s : ℝ) := ∫ x in E, fderiv ℝ φ (x+s • v) v
  have hd (t : ℝ) : HasDerivAt g (g' t) t := shifted_test_derivative hE hf hs v t
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let P := μ.real (ball x R)
  let : IsFiniteMeasure μ := ⟨hμ.total.trans_lt he.2⟩
  have hbd (t : ℝ) (ht : t ∈ Ico 0 a) : g' t ≤ P := by
    let ψ (x : Model.X n) := φ (x+t • v)
    let Z (x : Model.X n) := ψ x • v
    have hψ : ContDiff ℝ 1 ψ := hf.comp (contDiff_id.add contDiff_const)
    have hcψ : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.addRight (t • v))
    have hsZ : tsupport Z ⊆ ball x R := by
      refine (closure_minimal (t := closedBall x (r+a)) ?_ isClosed_closedBall).trans
        (closedBall_subset_ball hR)
      intro y hy
      have hy' : y+t • v ∈ ball x r := by
        by_contra h
        apply hy
        simp [Z,ψ,hz _ h]
      have hd₁ : dist y (y+t • v) ≤ a := by
        rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_right ht.1 hv).trans ht.2.le
      exact mem_closedBall.mpr (by linarith [dist_triangle y (y+t • v) x,mem_ball.mp hy'])
    have htZ : Model.test Z (ball x R) := by
      refine ⟨hψ.smul contDiff_const,hcψ.smul_right,hsZ,fun x => ?_⟩
      rw [show Z x = φ (x+t • v) • v from rfl, norm_smul]
      exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans (by simpa using hv)
    have heq (x : Model.X n) : Model.divField Z x = fderiv ℝ φ (x+t • v) v := by
      rw [divField_eq_traceDiv,traceDiv,
        show Z = (fun y => ψ y • v) from rfl,
        ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const v).fderiv]
      refine (LinearMap.trace_smulRight (fderiv ℝ ψ x).toLinearMap v).trans ?_
      change fderiv ℝ ψ x v = _
      have h₁ := (hf.differentiable (by simp) (x+t • v)).hasFDerivAt
      have h₂ := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • v)
      rw [show fderiv ℝ ψ x = _ from (h₁.comp x h₂).fderiv]
      rfl
    have hle : (∫ y in E, Model.divField Z y) ≤ μ.real (ball x R) := by
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
      rw [hμ _ isOpen_ball]
      exact le_iSup_of_le Z (le_iSup_of_le htZ le_rfl)
    simp only [heq] at hle
    exact hle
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
