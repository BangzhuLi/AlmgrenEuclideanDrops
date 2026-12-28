import Frontier.SmoothFluxBound

/-! The separate spatial bound comes from the joint C¹ norm. It can be
taken uniformly over a family of fields. -/
open MeasureTheory Set Filter LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {F : Model.X n × Model.X n → Model.X n} {C A B : ℝ}

def explicitBudget (n : ℕ) (A : ℝ) : ℝ :=
  let X := Model.X n
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  let I := (0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X)
  ‖tr‖ * (A * ‖I‖)

theorem FluxTest.of_C1 (hs : ContDiff ℝ 1 F) (hb : ∀ t, ‖F t‖ ≤ B)
    (ha : ∀ t, ‖fderiv ℝ F t‖ ≤ A)
    (hd : ∀ z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace F z y Q| ≤ C * inverseCost z Q) :
    FluxTest F C (explicitBudget n A) B := by
  refine ⟨hs,hb,fun z y => ?_,hd⟩
  let X := Model.X n
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  let I := (0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X)
  let D := fderiv ℝ F (z,y)
  rw [← Real.norm_eq_abs]
  exact (tr.le_opNorm (D.comp I)).trans
    (mul_le_mul_of_nonneg_left ((D.opNorm_comp_le I).trans
      (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg I))) (norm_nonneg tr))

theorem fluxTrace_neg (F : Model.X n × Model.X n → Model.X n) (z y : Model.X n)
    (Q : Model.X n →L[ℝ] Model.X n) :
    fluxTrace (-F) z y Q = -fluxTrace F z y Q := by
  unfold fluxTrace
  rw [fderiv_neg]
  simp only [ContinuousLinearMap.neg_comp,ContinuousLinearMap.toLinearMap_neg,map_neg]

theorem FluxTest.neg (h : FluxTest F C A B) : FluxTest (-F) C A B := by
  refine ⟨h.smooth.neg,fun t => ?_,fun z y => ?_,fun z y Q hs hp => ?_⟩
  · rw [Pi.neg_apply,norm_neg]
    exact h.bounded _
  · rw [fluxTrace_neg F,abs_neg]
    exact h.explicit _ _
  have he : slopeTrace (-F) z y Q = -slopeTrace F z y Q := by
    unfold slopeTrace
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_comp,ContinuousLinearMap.toLinearMap_neg,map_neg]
  rw [he,abs_neg]
  exact h.slope _ _ _ hs hp

end Crossing.Contact
end
