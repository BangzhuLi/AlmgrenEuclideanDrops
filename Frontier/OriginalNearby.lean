import Frontier.OriginalInverseBound
import Frontier.OriginalStationaryDeficit
import Frontier.CalibratedFrequent
import Frontier.ApproxInverse
import Frontier.DefectTransfer

/-! A single original transportation problem near a fixed limit body.
The target may be unbounded. The deficit, perimeter bound, regularity
of the slope map and all defect fields are conclusions or definitions. -/

open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {v c M : ℝ}

structure OriginalNearby (K : Set (Model.X n)) (v c M η : ℝ) where
  S : Set (Model.X n)
  E : Set (Model.X n)
  f : Model.X n → ℝ
  b : ℝ
  smooth : ContDiff ℝ 2 f
  stationary : StationaryGeometry f S b
  convex : ConvexOn ℝ S f
  bound : ∀ x ∈ S, b - f x ≤ M
  chord : ∀ p w, Outer S p w → ∀ y ∈ S, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)
  lower : {x | signedSupport K x ≤ -η} ⊆ S
  upper : S ⊆ {x | signedSupport K x ≤ η}
  mass : volume S = ENNReal.ofReal v
  target : Model.adm v E
  moment : IntegrableOn id E
  u : Model.X n → Model.X n
  L : ℝ≥0
  supports : Supports (envelope S) u S
  lip : LipschitzOnWith L u S
  φ : Model.X n → ℝ
  H : Model.X n → Model.X n →L[ℝ] Model.X n
  U : Model.X n → Model.X n →L[ℝ] Model.X n
  pair : ZeroScalePair S E (slope (envelope S) u 0) φ H U

namespace OriginalNearby
variable {η : ℝ}

def forward (h : OriginalNearby K v c M η) : Model.X n → Model.X n :=
  gradient h.φ ∘ slope (envelope h.S) h.u 0

def d (h : OriginalNearby K v c M η) : ℝ :=
  reducedInverseDeficit h.S h.E (slope (envelope h.S) h.u 0) (dualValue h.φ) h.H h.U
    (fun z => (radius (envelope h.S) h.u z)⁻¹)

def J (h : OriginalNearby K v c M η) : Model.X n → ℝ :=
  weightedInverseTrace (slope (envelope h.S) h.u 0) h.H
    (fun z => (radius (envelope h.S) h.u z)⁻¹)

theorem deficit (h : OriginalNearby K v c M η) (hn : 1 ≤ n) :
    OriginalDeficit h.f h.S h.E h.u h.φ h.H h.U :=
  h.pair.stationary_deficit hn h.stationary h.smooth h.convex h.supports h.lip
    h.target.2.1 (h.target.2.2.trans_ne ENNReal.ofReal_ne_top) h.moment

theorem defect (h : OriginalNearby K v c M η) (hn : 1 ≤ n) :
    TransportDefect h.S h.E (slope (envelope h.S) h.u 0) h.φ (dualValue h.φ) h.H h.U
      (fun z => (radius (envelope h.S) h.u z)⁻¹) h.J :=
  h.pair.exact_defect hn h.stationary.1 h.supports h.lip h.target.2.1
    (h.target.2.2.trans_ne ENNReal.ofReal_ne_top) (h.deficit hn).1

theorem nonnegative (h : OriginalNearby K v c M η) (hn : 1 ≤ n) : 0 ≤ h.d :=
  (h.deficit hn).2.2.2.1

theorem measurable (h : OriginalNearby K v c M η) (hn : 1 ≤ n) :
    AEMeasurable h.forward (volume.restrict h.S) :=
  (gradient_measurable h.φ).comp_aemeasurable
    (interior_slope_geometry hn h.stationary.1 h.supports h.lip).2.1

def trunc (h : OriginalNearby K v c M η) (u : Model.X n) : ℝ :=
  ∫ x in h.S, min 1 (‖h.forward x-x-u‖ ^ 2)

theorem trunc_min (h : OriginalNearby K v c M η) (hn : 1 ≤ n) :
    ∃ u, ∀ z, h.trunc u ≤ h.trunc z := by
  let _ : IsFiniteMeasure (volume.restrict h.S) :=
    ⟨by rw [restrict_apply_univ]; exact h.stationary.1.1.measure_lt_top⟩
  exact exists_truncated_shift ((h.measurable hn).sub aemeasurable_id).aestronglyMeasurable

theorem trunc_le (h : OriginalNearby K v c M η) (hn : 1 ≤ n) (hv : 0 ≤ v) (u : Model.X n) :
    h.trunc u ≤ v := by
  have hf : volume h.S ≠ ⊤ := h.stationary.1.1.measure_ne_top
  refine le_trans (integral_mono (trunc_displacement_integrable hf (h.measurable hn) u)
    (integrableOn_const (C := (1:ℝ)) hf) (fun _ => min_le_left _ _)) ?_
  rw [setIntegral_const,smul_eq_mul,mul_one, measureReal_def, h.mass, ENNReal.toReal_ofReal hv]

end OriginalNearby

end Crossing.Contact
end
