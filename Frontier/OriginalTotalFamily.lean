import Frontier.OriginalOuterFamily
import Frontier.OriginalStationaryDeficit
import Frontier.InnerTransport
import Frontier.AlignmentTransfer

/-! A single translation for the boundary term, the two volume layers
and the truncated displacement. Variational perimeter formulation. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Alignment
variable {n : ℕ} {r R c v : ℝ}

theorem original_total_family (hn : 1 ≤ n) (hv : 0 < v) (hr : 0 < r)
    (hr' : r ≤ 1) (hR : 0 < R) (hc : 0 < c) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K E : Set (Model.X n)} {g φ : Model.X n → ℝ} {a : ℝ}
        {u : Model.X n → Model.X n} {L₀ : ℝ≥0} {x : Model.X n}
        {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {μ : Measure (Model.X n)},
        StationaryGeometry g K a → volume.real K = v → ContDiff ℝ 2 g → ConvexOn ℝ K g → (∀ y ∈ K, a - g y ≤ M) →
        Supports (envelope K) u K → LipschitzOnWith L₀ u K →
        closedBall x r ⊆ K → InnerSpheres K r → K ⊆ closedBall (0 : Model.X n) R →
        QuadraticSupport K c →
        Model.finitePerimeter E → volume E = volume K → IntegrableOn id E →
        ZeroScalePair K E (slope (envelope K) u 0) φ H U →
        IsPerimeterMeasure E μ →
        ∀ t : Model.X n,
          let p := slope (envelope K) u 0
          let Y := gradient φ ∘ p
          let d := reducedInverseDeficit K E p (dualValue φ) H U
            (fun z => (radius (envelope K) u z)⁻¹)
          let e := ∫ z in K, min 1 (‖Y z-z-t‖^2)
          total K E Y μ t ≤ C * (e+d) := by
  obtain ⟨L,hL,hout⟩ := original_outer_family hn hr hR hc M
  have hR' : 0 ≤ 2*R := by positivity
  have hfactor := exteriorFactor_pos hv hr hR' n
  refine ⟨full n v r (exteriorFactor n v r (2*R) * L),by unfold full; positivity,?_⟩
  intro K E g φ a u L₀ x H U μ h hvol hg hcv hm hu hl hb hi hK hch he hvE hE ht hμ t p Y d e
  have hfin := hvE.trans_ne h.1.1.measure_ne_top
  have hd := ht.stationary_deficit hn h hg hcv hu hl he hfin hE
  have h₁ : cost K Y t + boundary K μ t + (∫ y in E, outerHeight K t y) ≤ L * (e+d) :=
    hout h hcv hm hu hl hb hi hK hch he hfin ht hd hμ t
  have hdiam (z) (hz : z ∈ K) (y) (hy : y ∈ K) : ‖z-y‖ ≤ 2*R := by
    linarith only [norm_sub_le z y,mem_closedBall_zero_iff.mp (hK hz),
      mem_closedBall_zero_iff.mp (hK hy)]
  exact total_of_three hn h.1 hvol hr hr' hb he.1 hvE
    (three_of_exterior hn h.1 hvol hr hr' hb hR' hdiam he hvE hμ h₁)

end Crossing.Contact
end
