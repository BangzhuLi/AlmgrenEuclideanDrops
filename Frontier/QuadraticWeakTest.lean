module

public import Frontier.RelativeMoll
public import Frontier.DirectionParts
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! A local estimate for a bounded vector displacement. The support
of the scalar tests lies in the prescribed open region U, not in the
interior of the target E. The latter distinction matters for the zero
extension at a finite-perimeter boundary. -/
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}

def QuadraticWeakTest (U : Set (Model.X n)) (Z : Model.X n → Model.X n) (d : ℝ) : Prop :=
  ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
    (∀ y, |f y| ≤ 1) →
    ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |∫ y, fderiv ℝ f y v * inner ℝ (Z y) w| ≤ d + (∫ y, f y ^ 2) / 2

/-- A distributional error of order b plus an absolutely continuous
error controlled by √e + e gives the quadratic weak test. The residual
density may depend on the test. -/
theorem quadraticWeakTest_of_density {Y : Model.X n → Model.X n}
    (hm : MeasurableSet E) (hD : 0 ≤ D)
    (he : IntegrableOn e E volume) (hp : ∀ᵐ y ∂volume.restrict E, 0 ≤ e y)
    (h : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ y, |f y| ≤ 1) →
      ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ F : Model.X n → ℝ, IntegrableOn F E volume ∧
        (∀ᵐ y ∂volume.restrict E, |F y| ≤ |f y| * D * (Real.sqrt (e y) + e y)) ∧
        |(∫ y in E, fderiv ℝ f y v * inner ℝ (Y y) w) + ∫ y in E, F y| ≤ b) :
    QuadraticWeakTest U (E.indicator Y) (b + (D^2/2+D) * ∫ y in E, e y) := by
  intro f hf hc hu h1 v w hv hw
  obtain ⟨F,hFi,hF,hb⟩ := h f hf hc hu h1 v w hv hw
  have hsq : Integrable (fun y => f y ^ 2) volume :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp_rw [sq]
      exact hc.mul_right)
  have hsq' : IntegrableOn (fun y => f y ^ 2) E volume := hsq.integrableOn
  have hbound : |∫ y in E, F y| ≤ (∫ y, f y ^ 2) / 2 + (D^2/2+D) * ∫ y in E, e y := by
    have h₁ : |∫ y in E, F y| ≤ ∫ y in E, |F y| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict E) F)
    have h₂ : (∫ y in E, |F y|) ≤
        ∫ y in E, f y^2 / 2 + (D^2/2+D) * e y := by
      refine integral_mono_ae hFi.abs ((hsq'.div_const 2).add (he.const_mul _)) ?_
      filter_upwards [hp,hF] with y hy hFy
      refine hFy.trans ?_
      change _ ≤ f y ^ 2 / 2 + (D^2/2+D) * e y
      have hs := sq_nonneg (|f y| - D * Real.sqrt (e y))
      rw [sub_sq,mul_pow,sq_abs,Real.sq_sqrt hy] at hs
      linarith only [hs,mul_le_mul_of_nonneg_right (h1 y) (mul_nonneg hD hy)]
    rw [integral_add (hsq'.div_const 2) (he.const_mul _),integral_div,integral_const_mul] at h₂
    exact (h₁.trans h₂).trans (add_le_add
      (div_le_div_of_nonneg_right (setIntegral_le_integral hsq
        (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num)) le_rfl)
  have heq : (fun y => fderiv ℝ f y v * inner ℝ (E.indicator Y y) w) =
      E.indicator (fun y => fderiv ℝ f y v * inner ℝ (Y y) w) := by
    ext y
    by_cases hy : y ∈ E <;> simp [hy]
  rw [heq,integral_indicator hm]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hbound).1,(abs_le.mp hbound).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]


end Crossing.Contact
end
