import Frontier.JetTarget
import Frontier.ZeroScalePair

/-! Identification for the actual Borel representatives of a zero-scale pair.
No choice of a new inverse jet or optimal plan. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Cycles Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n → Model.X n}
    {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem ZeroScalePair.inverse_directional_density
    (h : ZeroScalePair K E p φ H U) {x : Model.X n} (hx : x ∈ interior (dualDomain φ)) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ interior (dualDomain φ) ∧
      ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
        DirectionalMeasureOn (ball x r) (gradient (dualValue φ)) v v μ ∧
        ∀ᵐ y ∂volume.restrict E, y ∈ ball x r →
          (μ.rnDeriv volume y).toReal = inner ℝ v (U y v) :=
  local_hessian_density (dualValue_convex φ) h.inverse_hessian hx

theorem ZeroScalePair.forward_directional_density
    (h : ZeroScalePair K E p φ H U) (x : Model.X n) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
      DirectionalMeasureOn (ball x r) (gradient φ) v v μ ∧
      ∀ᵐ y ∂volume, y ∈ ball x r →
        (μ.rnDeriv volume y).toReal = inner ℝ v (H y v) := by
  have hj : ∀ᵐ y ∂volume.restrict univ, HessianAt φ (H y) y := by
    rw [Measure.restrict_univ]
    exact h.forward_hessian
  obtain ⟨r,hr,_,hd⟩ := local_hessian_density h.convex hj
    (show x ∈ interior univ by simp)
  rw [Measure.restrict_univ] at hd
  exact ⟨r,hr,hd⟩

end Crossing.Contact
end
