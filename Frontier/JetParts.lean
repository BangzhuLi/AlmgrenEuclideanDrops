import Frontier.SmallBallMask
import Frontier.Hessian

/-! Local testing of the directional derivative of a measurable field. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

/-- Distributional derivative in direction v of the w component.
Only tests inside U are used. -/
def DirectionalMeasureOn (U : Set (Model.X n)) (Y : Model.X n → Model.X n)
    (v w : Model.X n) (μ : Measure (Model.X n)) : Prop :=
  ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
    Integrable (fun y => fderiv ℝ f y v * inner ℝ (Y y) w) volume ∧
    (∫ y, f y ∂μ) = - ∫ y, fderiv ℝ f y v * inner ℝ (Y y) w

theorem affine_directional_test (A : Model.X n →L[ℝ] Model.X n)
    (p x v w : Model.X n) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun y => fderiv ℝ f y v * inner ℝ (p + A (y-x)) w) volume ∧
    (∫ y, f y) * inner ℝ (A v) w =
      - ∫ y, fderiv ℝ f y v * inner ℝ (p + A (y-x)) w := by
  let T := fun y => p + A (y-x)
  have hT : ContDiff ℝ 1 T :=
    contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have dT (y) : fderiv ℝ T y = A := by
    have hd : HasFDerivAt (fun z => z-x) (ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).sub_const x
    exact ((A.hasFDerivAt.comp y hd).const_add p).fderiv
  obtain ⟨_,hi,he⟩ := comp_directional_by_parts (E := univ) hf hc
    (by simp) hT contDiff_id v w
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, dT,
    integrableOn_univ, setIntegral_univ, integral_mul_const] at hi he
  exact ⟨hi,he⟩

end Crossing.Contact
end
