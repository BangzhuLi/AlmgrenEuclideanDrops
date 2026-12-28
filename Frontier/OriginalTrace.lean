import Frontier.DomainTrace
import Frontier.PairDensity

/-! The scalar singular Hessian trace on the original Ω_E.
There is no bounded-target or global trace-mass hypothesis. -/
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

theorem ZeroScalePair.inverse_trace_split
    (h : ZeroScalePair K E p φ H U) (he : MeasurableSet E) :
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    (∀ᵐ y ∂volume.restrict E, y ∈ Ω) ∧
    ∃ (A : Model.X n → Model.X n →L[ℝ] Model.X n) (m : Measure (Model.X n)),
      Measurable A ∧ EqOn A U E ∧
      (∀ᵐ y ∂volume.restrict Ω, HessianAt (dualValue φ) (A y) y) ∧
      SigmaFinite m ∧ m Ωᶜ = 0 ∧ TraceMeasureOn Ω (dualValue φ) m ∧
      (∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω → m V < ⊤) ∧
      m.singularPart volume ⟂ₘ volume ∧
      m = m.singularPart volume + (volume.restrict Ω).withDensity
        (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (A y).toLinearMap)) := by
  intro Ω
  obtain ⟨hΩ,hi,hc⟩ := h.support_hull
  obtain ⟨A,hm,heq,ha⟩ := h.inverse_hessian_extension he
  have ho : IsOpen Ω := isOpen_interior
  have hh : ∀ᵐ y ∂volume.restrict Ω, HessianAt (dualValue φ) (A y) y :=
    ae_mono (Measure.restrict_mono hi le_rfl) ha
  have hj : ∀ᵐ y ∂volume.restrict (interior Ω), HessianAt (dualValue φ) (A y) y := by
    rwa [ho.interior_eq]
  obtain ⟨m,hd⟩ := convex_distributional_trace hc hj
  rw [ho.interior_eq] at hd
  exact ⟨hΩ,A,m,hm,heq,hh,hd⟩

end Crossing.Contact
end
