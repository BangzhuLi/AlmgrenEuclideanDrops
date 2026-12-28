import Frontier.HessianChartDensity
import Frontier.InverseExtension
import Frontier.OriginalSurface
import Frontier.OriginalMaps

/-! The given inverse jet works in the original surface estimate and is
also the density in compact subdomains of the same effective hull. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

open Crossing.Cycles Crossing.Jacobian
variable {K : Set (Model.X n)} {p u : Model.X n → Model.X n}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem ZeroScalePair.surface_passage_with_density
    (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U) (hn : 1 ≤ n)
    (hk : Model.body K) (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    let D := interior (dualDomain φ)
    SurfaceInversePassage E (dualValue φ) U ∧
    (∀ᵐ y ∂volume.restrict E, y ∈ Ω) ∧ Ω ⊆ D ∧
    ∃ A : Model.X n → Model.X n →L[ℝ] Model.X n,
      Measurable A ∧ EqOn A U E ∧
      (∀ᵐ y ∂volume.restrict D, HessianAt (dualValue φ) (A y) y) ∧
      ∀ V : Set (Model.X n), IsOpen V → IsCompact (closure V) → closure V ⊆ D →
      ∀ (ι : Type) [Countable ι] (b : ι → Model.X n),
        FrameDensityOn V E (dualValue φ) U b ∧
        FrameDensityOn V D (dualValue φ) A b := by
  intro Ω D
  obtain ⟨A,hm,heq,hd⟩ := h.inverse_hessian_extension he.1
  refine ⟨h.surface_passage hn hk hu hl he hv,h.support_hull.1,
    h.support_hull.2.1,A,hm,heq,hd,?_⟩
  intro V ho hV hs ι _ b
  exact ⟨convex_frame_density_on (dualValue_convex φ) h.inverse_hessian ho hV hs b,
    convex_frame_density_on (dualValue_convex φ) hd ho hV hs b⟩

end Crossing.Contact
end
