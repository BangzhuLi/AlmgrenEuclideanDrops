import Frontier.OriginalTraceBound
import Frontier.StationaryPair

/-! The reduced deficit estimate holds at every admissible support
and original pairing. Neither is selected in the conclusion. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n}
    {L : ℝ≥0} {g φ : Model.X n → ℝ} {a : ℝ}
    {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem ZeroScalePair.stationary_deficit (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hn : 1 ≤ n) (h : StationaryGeometry g K a) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ K g) (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hE : IntegrableOn id E) :
    OriginalDeficit g K E u φ H U := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN,ho⟩ := geometric_normal h
  obtain ⟨c,hc₀,hd⟩ := geometric_support_gap_of_stationary h
  have hsc := strict_of_support_gap h.1.1.isClosed h.1.2.1 h.1.2.2 hc₀ hd
  exact zero_scale_paired_deficit_of_moment hn h.1 hu hl hsc hN ho (collar_stationary_law h) hg hc
    he hv ht.convex hE ht.inverse_hessian ht.forward_field ht.forward_hessian ht.push ht.left

end Crossing.Contact
end
