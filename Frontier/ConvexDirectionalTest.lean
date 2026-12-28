import Frontier.Alexandrov
import Frontier.DirectionParts
import Frontier.DirectionalLimit

/-! A distributional directional Hessian is positive, before any density identification. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex

variable {n : ℕ} {φ ψ : Model.X n → ℝ} {L : ℝ≥0}

/-- On C¹ tests, a convex Lipschitz potential gives an integrable gradient
pairing. Its negative is nonnegative on nonnegative tests, for every direction. -/
theorem convex_directional_test (hc : ConvexOn ℝ univ ψ) (hl : LipschitzWith L ψ)
    (v : Model.X n) (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => fderiv ℝ φ y v * inner ℝ (gradient ψ y) v) volume ∧
    ((∀ x, 0 ≤ φ x) → 0 ≤ -∫ y, fderiv ℝ φ y v * inner ℝ (gradient ψ y) v) := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence hc hl
  obtain ⟨U,_,hU⟩ := ae_convex_hessian volume hc
  have lim := directional_test_limit (E := univ) (Y := fun i => gradient (u i))
    (T := gradient ψ) hf hs v v (fun i => gradient_measurable (u i))
    (fun i => gradient_norm_le_lip (hu.1 i).2.2)
    ((ae_restrict_of_ae hU).mono (fun y hy => (hu.2 y (U y) hy).1))
  simp only [integrableOn_univ, setIntegral_univ] at lim
  refine ⟨lim.1,fun hp => ?_⟩
  apply ge_of_tendsto lim.2.neg
  refine Eventually.of_forall fun i => ?_
  have hi := (comp_directional_by_parts (E := univ) hf hs (by simp) contDiff_id
    (smooth_gradient_C1 (hu.1 i).1) v v).2.2
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, setIntegral_univ] at hi
  rw [← hi]
  refine integral_nonneg fun y => mul_nonneg (hp y) ?_
  rw [real_inner_comm]
  exact (smooth_gradient_psd (hu.1 i).1 (hu.1 i).2.1 y).2 v

end Crossing.Contact
end
