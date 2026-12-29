module

public import Frontier.LayerFluxPassage
public import Frontier.CalibratedInverse
public import Frontier.CalibratedShift

@[expose] public section

/-! Global flux comparison on the selected transport graph. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)}
  {V q p : Model.X n → Model.X n} {τ s ψ φ Φ β J : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L R : ℝ≥0}
  {y z : Model.X n} {A B C w : ℝ} {D : Model.X n →L[ℝ] ℝ}
  {Q : Model.X n →L[ℝ] Model.X n}

variable {g : Model.X n → ℝ} {v : ℝ} {F G : ℕ → Set (Model.X n)}
  {d η ε : ℕ → ℝ} {S : ℕ → Model.X n → ℝ}

theorem CalibratedFailure.layer_flux (h : CalibratedFailure g v K F G d η ε) (j : ℕ)
    (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ (τ y)^2)
    (ht : ContDiff ℝ 1 τ) (hA : 0 < A) (ht₀ : ∀ y, |τ y| ≤ A)
    (ht₁ : ∀ y, ‖fderiv ℝ τ y‖ ≤ A)
    (ha : LayerFluxApprox s A S) :
    let q := gradient (h.graph j).ψ
    let Z := fun y => layerFluxDensity τ y (q y) (s (q y)) (fderiv ℝ s (q y)) ((h.graph j).U y)
    IntegrableOn Z (F j) volume ∧
      (∫ y in F j, traceDiv V y) ≤ 8*A^2 * inverseLoss (F j) (h.graph j).ψ (h.graph j).U +
        (∫ y in F j, Z y) ∧
      (∫ y in F j, traceDiv V y) ≤ 8*A^2 * d j + (∫ x in G j, Z (h.forward j x)) := by
  intro q Z
  have hp := layer_flux_passage (h.failure.bounded j) (h.failure.target j).2.1
    (h.graph j).transport (h.graph j).defect hV hb ht hA ht₀ ht₁ ha
  have hJ : 0 ≤ ∫ x in G j, (h.graph j).J x :=
    integral_nonneg_of_ae (h.graph j).defect.nonneg
  have hle := (le_add_of_nonneg_right hJ).trans_eq (h.graph j).total
  have hZ : IntegrableOn Z (F j) volume := hp.fint
  refine ⟨hZ,hp.slack,?_⟩
  have hmap := h.forward_push j
  have hZ' : Integrable Z ((volume.restrict (G j)).map (h.forward j)) := by
    rw [hmap]
    exact hZ
  have htransfer : (∫ x in G j, Z (h.forward j x)) = ∫ y in F j, Z y :=
    (integral_map (h.forward_measurable j) hZ'.aestronglyMeasurable).symm.trans (by rw [hmap])
  rw [htransfer]
  exact hp.slack.trans (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity)) le_rfl)

end Crossing.Contact
end
