import Frontier.OriginalTrace
import Frontier.OriginalTransport

/-! Construct the unregularized pair and identify both Hessian densities
before testing. No transport jet or representing measure is an input. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

open Crossing.Cycles Crossing.Jacobian
variable {K : Set (Model.X n)} {u : Model.X n → Model.X n}

theorem exists_original_density_passage (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (he : Model.finitePerimeter E) (hv : volume E = volume K) :
    let p := slope (envelope K) u 0
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    (∃ φ H U, ZeroScalePair K E p φ H U) ∧
    ∀ φ H U, ZeroScalePair K E p φ H U →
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
  intro p Ω
  refine ⟨exists_zero_scale_pair hn hk hu hl hc he.1 hv,?_⟩
  intro φ H U h
  obtain ⟨ht,hΩ,hi,A,hm,ha,hH,hct⟩ :=
    h.surface_passage_with_density hn hk hu hl he (hv.trans_ne hk.1.measure_lt_top.ne)
  have ho : IsOpen Ω := isOpen_interior
  have hj : ∀ᵐ y ∂volume.restrict (interior Ω), HessianAt (dualValue φ) (A y) y := by
    rw [ho.interior_eq]
    exact ae_mono (Measure.restrict_mono hi le_rfl) hH
  obtain ⟨m,hd⟩ := convex_distributional_trace h.support_hull.2.2 hj
  rw [ho.interior_eq] at hd
  refine ⟨h.original hn hk hu hl hc,ht,hΩ,hi,?_,A,m,hm,ha,hH,hct,hd⟩
  intro V hV hK ι _ b
  exact convex_frame_density_on h.convex (by rw [Measure.restrict_univ]; exact h.forward_hessian)
    hV hK (by simp) b

end Crossing.Contact
end
