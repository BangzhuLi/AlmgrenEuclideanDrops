import Frontier.TraceLocalLoss
import Frontier.InverseLossReal
import Frontier.ApproxDefect

/-! Both local masses are finite, and the inverse integral is integrable.
The estimate uses the same real inverseLoss as the transport comparison. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem TraceMeasureOn.local_inverse_loss_real [SFinite m]
    (ht : TraceMeasureOn Ω ψ m) (ho : IsOpen Ω) (hc : ConvexOn ℝ Ω ψ)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hΩ : ∀ᵐ y ∂volume.restrict E, y ∈ Ω) (hH : Measurable H)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (hfinite : ∀ A, IsOpen A → IsCompact (closure A) → closure A ⊆ Ω → m A < ⊤)
    (hdec : m = m.singularPart volume + (volume.restrict Ω).withDensity
      (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)))
    (hV : IsOpen V) (hkV : IsCompact (closure V))
    (hU : IsOpen U) (hVU : closure V ⊆ U) (hUΩ : U ⊆ Ω)
    (hB : 0 ≤ B)
    (hb : ∀ x ∈ U, ∀ w, (∀ z ∈ Ω, ψ x + inner ℝ w (z-x) ≤ ψ z) → ‖w‖ ≤ B) :
    IntegrableOn (fun y => inverseCost (gradient ψ y) (H y)) E volume ∧
    m.singularPart volume (V ∩ volumeDensityOne E) < ⊤ ∧
    m.singularPart volume (V ∩ reducedBoundary E) < ⊤ ∧
    perimeterMeasure E V < ⊤ ∧
    (1 - B / W B) * (perimeterMeasure E).real V +
      (W B ^ 3)⁻¹ * ((m.singularPart volume).real (V ∩ volumeDensityOne E) +
        1/2 * (m.singularPart volume).real (V ∩ reducedBoundary E)) ≤ inverseLoss E ψ H := by
  have h := ht.local_inverse_loss ho hc hn he hv hΩ hH hh hfinite hdec hV hkV hU hVU
    hUΩ hB hb
  have h₀ : 0 < 1 - B / W B := by
    apply sub_pos.mpr
    apply (div_lt_one (W_pos B)).mpr
    by_contra! h'
    have ha := (sq_le_sq₀ (W_pos B).le hB).mpr h'
    rw [W_sq, Real.norm_eq_abs, sq_abs] at ha
    linarith
  obtain ⟨hf,h₁,h₂,h₃,h₄⟩ :=
    weighted_loss_real (inv_pos.mpr (pow_pos (W_pos B) 3)) h₀ he.2 h
  obtain ⟨hi,hint⟩ := inverse_integrable_of_lintegral hH hh hf
  refine ⟨hi,h₁,h₂,h₃,?_⟩
  rw [inverseLoss,hint]
  exact h₄

end Crossing.Contact
end
