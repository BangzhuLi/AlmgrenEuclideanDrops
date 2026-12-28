import Frontier.PairDirectional

/-! Extend the actual inverse jet on the target to a Borel field on the
ambient effective domain, leaving it pointwise unchanged on the target. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

open Crossing.Cycles Crossing.Jacobian
variable {K : Set (Model.X n)} {p : Model.X n → Model.X n}
    {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem ZeroScalePair.inverse_hessian_extension
    (h : ZeroScalePair K E p φ H U) (he : MeasurableSet E) :
    ∃ A : Model.X n → Model.X n →L[ℝ] Model.X n,
      Measurable A ∧ EqOn A U E ∧
        ∀ᵐ y ∂volume.restrict (interior (dualDomain φ)),
          HessianAt (dualValue φ) (A y) y := by
  classical
  obtain ⟨W,hm,hw⟩ := ae_convex_hessian_on volume (dualValue_convex φ)
  refine ⟨E.piecewise U W,h.inverse_field.piecewise he hm,?_,?_⟩
  · intro y hy
    simp only [Set.piecewise, ite_eq_left hy]
  apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
  filter_upwards [hw, (ae_restrict_iff' he).mp h.inverse_hessian] with y hy hu
  intro hd
  by_cases hE : y ∈ E
  · simpa only [Set.piecewise,ite_eq_left hE] using hu hE
  simpa only [Set.piecewise,ite_eq_right hE] using hy hd

end Crossing.Contact
end
