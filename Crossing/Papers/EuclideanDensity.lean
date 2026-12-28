import Frontier.FullDensityPassage
import Frontier.StationaryPair

/-! Paper I, the unregularized pair and compensated inverse tests.
The one support field works for all targets. The tests, the transport
identities and the distributional densities use the very same potentials. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing Crossing.Contact Crossing.Cycles Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_density_passage (hn : 1 ≤ n) (h : StationaryGeometry g K a)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ K g) :
    ∃ (L : ℝ≥0) (u : Model.X n → Model.X n), LipschitzOnWith L u K ∧
      Supports (envelope K) u K ∧
      ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E = volume K →
        let p := slope (envelope K) u 0
        let Ω := interior (convexHull ℝ (volume.restrict E).support)
        (∃ φ H U, ZeroScalePair K E p φ H U) ∧
        ∀ φ H U, ZeroScalePair K E p φ H U →
          (IntegrableOn id E → OriginalDeficit g K E u φ H U) ∧
          (∃ T, OriginalTransport K E p T φ H U) ∧
          SurfaceInversePassage E (dualValue φ) U ∧
          (∀ᵐ y ∂volume.restrict E, y ∈ Ω) ∧ Ω ⊆ interior (dualDomain φ) ∧
          (∀ V : Set (Model.X n), IsOpen V → IsCompact (closure V) →
            ∀ (ι : Type) [Countable ι] (b : ι → Model.X n), FrameDensityOn V univ φ H b) ∧
          ∃ (A : Model.X n → Model.X n →L[ℝ] Model.X n) (m : Measure (Model.X n)),
            Measurable A ∧ EqOn A U E ∧
            (∀ᵐ y ∂volume.restrict (interior (dualDomain φ)), HessianAt (dualValue φ) (A y) y) ∧
            (∀ V : Set (Model.X n), IsOpen V → IsCompact (closure V) →
              closure V ⊆ interior (dualDomain φ) → ∀ (ι : Type) [Countable ι] (b : ι → Model.X n),
                FrameDensityOn V E (dualValue φ) U b ∧
                FrameDensityOn V (interior (dualDomain φ)) (dualValue φ) A b) ∧
            SigmaFinite m ∧ m Ωᶜ = 0 ∧ TraceMeasureOn Ω (dualValue φ) m ∧
            (∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω → m V < ⊤) ∧
            m.singularPart volume ⟂ₘ volume ∧
            m = m.singularPart volume + (volume.restrict Ω).withDensity
              (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (A y).toLinearMap)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨L,u,hl,hu,ha⟩ := stationary_original_pair hn h hg hc
  obtain ⟨c,hc₀,hd⟩ := geometric_support_gap_of_stationary h
  have hs := strict_of_support_gap h.1.1.isClosed h.1.2.1 h.1.2.2 hc₀ hd
  refine ⟨L,u,hl,hu,?_⟩
  intro E he hv p Ω
  obtain ⟨h₁,h₂⟩ := exists_original_density_passage hn h.1 hu hl hs he hv
  refine ⟨h₁,?_⟩
  intro φ H U hp
  exact ⟨(ha.2 E he hv |>.2.2 φ H U hp).2,h₂ φ H U hp⟩

end Crossing.Papers.EuclideanDrops
end
