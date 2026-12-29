module

public import Frontier.SlabDerivative
public import Frontier.PerimeterTest
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Scalar translation estimate dual to the variational perimeter.
No regularity or boundedness of the set is needed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {φ : Model.X n → ℝ}

theorem shifted_test_derivative (hE : volume E ≠ ⊤)
    (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (v : Model.X n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in E, φ (x+s • v))
      (∫ x in E, fderiv ℝ φ (x+t • v) v) t := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.lt_top⟩
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hd
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf.continuous
  have hc (s : ℝ) : Continuous (fun x => φ (x+s • v)) :=
    hf.continuous.comp (continuous_id.add continuous_const)
  have hi : Integrable (fun x => φ (x+t • v)) (volume.restrict E) :=
    (integrable_const C).mono' (hc t).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  have hm : Continuous (fun x => fderiv ℝ φ (x+t • v) v) :=
    (hd.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s : ℝ => fun x => φ (x+s • v))
    (F' := fun s : ℝ => fun x => fderiv ℝ φ (x+s • v) v)
    (x₀ := t) (bound := fun _ => M * ‖v‖) univ_mem
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) hi hm.aestronglyMeasurable
    (ae_of_all _ fun x s _ => ?_) (integrable_const _) (ae_of_all _ fun x s _ => ?_)).2
  · exact ((fderiv ℝ φ (x+s • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg v))
  · have hv : HasDerivAt (fun u : ℝ => x+u • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hv

theorem shifted_test_perimeter (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    (v : Model.X n) (hv : ‖v‖ ≤ 1) (a : ℝ) (ha : 0 < a) :
    (∫ x in E, φ (x+a • v)) - (∫ x in E, φ x) ≤ a * (Model.perimeter E).toReal := by
  let g (s : ℝ) := ∫ x in E, φ (x+s • v)
  let g' (s : ℝ) := ∫ x in E, fderiv ℝ φ (x+s • v) v
  have hd (t : ℝ) : HasDerivAt g (g' t) t := shifted_test_derivative hE hf hs v t
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let P := (Model.perimeter E).toReal
  have hbd (t : ℝ) : g' t ≤ P := by
    let ψ (x : Model.X n) := φ (x+t • v)
    let Z (x : Model.X n) := ψ x • v
    have hψ : ContDiff ℝ 1 ψ := hf.comp (contDiff_id.add contDiff_const)
    have hcψ : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.addRight (t • v))
    have htZ : Model.test Z univ := by
      refine ⟨hψ.smul contDiff_const,hcψ.smul_right,subset_univ _,fun x => ?_⟩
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
    have hle : (∫ x in E, Model.divField Z x) ≤ (Model.perimeter E).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal he.2.ne).mp
        (le_iSup_of_le Z (le_iSup_of_le htZ le_rfl))
    simp only [heq] at hle
    exact hle
  have hcomp (t : ℝ) : HasDerivAt (fun s => g 0 + s * P) P t := by
    simpa using ((hasDerivAt_id' t).mul_const P).const_add (g 0)
  have hle : g a ≤ g 0 + a * P :=
    image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := a)
      (B := fun s => g 0 + s * P) (B' := fun _ => P)
      hc.continuousOn (fun x _ => (hd x).hasDerivWithinAt)
      (by simp) (by fun_prop) (fun x _ => (hcomp x).hasDerivWithinAt)
      (fun x _ => hbd x) (right_mem_Icc.mpr ha.le)
  simpa only [g,P,zero_smul,add_zero] using sub_le_iff_le_add'.mpr hle

end Crossing.Contact
end
