import Frontier.LocalInverseReal

/-! The global nonnegative deficit needs no slope hypothesis. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem TraceMeasureOn.inverse_integrable_nonneg [SFinite m]
    (ht : TraceMeasureOn Ω ψ m) (ho : IsOpen Ω) (hc : ConvexOn ℝ Ω ψ)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hΩ : ∀ᵐ y ∂volume.restrict E, y ∈ Ω) (hH : Measurable H)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (hfinite : ∀ A, IsOpen A → IsCompact (closure A) → closure A ⊆ Ω → m A < ⊤)
    (hdec : m = m.singularPart volume + (volume.restrict Ω).withDensity
      (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap))) :
    IntegrableOn (fun y => inverseCost (gradient ψ y) (H y)) E volume ∧
    0 ≤ inverseLoss E ψ H := by
  obtain ⟨hi,_,_,_,h⟩ := ht.local_inverse_loss_real ho hc hn he hv hΩ hH hh hfinite hdec
    (V := ∅) (U := ∅) (B := 0) isOpen_empty (by simp) isOpen_empty
    (by simp) (empty_subset _) le_rfl (by simp)
  refine ⟨hi,?_⟩
  simpa using h

end Crossing.Contact
end
