import Crossing.Papers.EuclideanDensity
import Frontier.OriginalInverseEstimate
import Frontier.RegularizedInverseTests

/-! Paper I, Lemma 4.2. Keep the same support, actual pair, measurable
Hessian extension and trace measure as in the joint density theorem.
The moment condition occurs only in the original comparison deficit. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing Crossing.Contact Crossing.Cycles Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_local_inverse_loss (hn : 1 ≤ n) (h : StationaryGeometry g K a)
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
          RegularizedInverseTests E Ω φ U ∧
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
            LocalInverseEstimate E Ω φ U m ∧
            m = m.singularPart volume + (volume.restrict Ω).withDensity
              (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (A y).toLinearMap)) := by
  obtain ⟨L,u,hl,hu,hpair⟩ := stationary_density_passage hn h hg hc
  refine ⟨L,u,hl,hu,?_⟩
  intro E he hv p Ω
  obtain ⟨hex,hall⟩ := hpair E he hv
  refine ⟨hex,?_⟩
  intro φ H U hp
  obtain ⟨hd,ht,hs,hΩ,hi,hf,A,m,hA,heq,hh,hct,hσ,hzero,htr,hm,hμ,hdec⟩ := hall φ H U hp
  let : SigmaFinite m := hσ
  have hvol : volume E ≠ ⊤ := hv.trans_ne h.1.1.measure_lt_top.ne
  exact ⟨hd,ht,hs,hp.regularized_inverse_tests hn he hvol,hΩ,hi,hf,
    A,m,hA,heq,hh,hct,hσ,hzero,htr,hm,hμ,
    hp.local_inverse_estimate hn he hvol hA heq htr hm hdec,hdec⟩

end Crossing.Papers.EuclideanDrops
end
