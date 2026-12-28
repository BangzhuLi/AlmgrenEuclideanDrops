import Frontier.TraceFatou

/-! The full absolutely continuous term can be recovered while retaining the
trace mass of the singular component, with the boundary coefficient 1/2. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k ζ ψ φ : Model.X n → ℝ} {r : ℝ} {L : ℝ≥0}
  {m : Measure (Model.X n)} {V U : Set (Model.X n)}

theorem TraceMeasureOn.potentialMoll_liminf [SFinite m]
    (h : TraceMeasureOn V ψ m) (ho : IsOpen U) (hu : U ⊆ V) (hU : m U < ⊤)
    {Φ : ℕ → Model.X n → ℝ} {B : ℕ → ℝ≥0} {s : ℕ → ℝ}
    (he : ∀ᶠ i in atTop, EqOn ψ (Φ i) U)
    (hl : ∀ i, LipschitzWith (B i) (Φ i)) (hv : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hev : ∀ z, k (-z) = k z) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hz : ∀ z, 0 ≤ ζ z)
    (hS : tsupport ζ ⊆ U) (hr : Tendsto s atTop (𝓝[>] 0))
    {S E : Set (Model.X n)} {a : Model.X n → ℝ}
    (hn : 1 ≤ n) (hE : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hΩ : ∀ᵐ x ∂volume.restrict E, x ∈ V) (ha : Measurable a)
    (hdec : m = m.singularPart volume + (volume.restrict V).withDensity
      (fun x => ENNReal.ofReal (a x))) (hs' : ∀ x ∈ S, ζ x = 1) :
    m.singularPart volume (S ∩ volumeDensityOne E) +
      (1/2 : ℝ≥0∞) * m.singularPart volume (S ∩ reducedBoundary E) +
      (∫⁻ y in E, ENNReal.ofReal (ζ y * a y)) ≤
    liminf (fun i => ∫⁻ y in E, ENNReal.ofReal (ζ y * LinearMap.trace ℝ (Model.X n)
      (fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) y).toLinearMap)) atTop := by
  refine le_trans (kernel_split_liminf hn hE hvol hΩ ha hdec hk.continuous hs hp hev
    hm hζ hz hs' hr) (le_of_eq (liminf_congr ?_))
  filter_upwards [h.potentialMoll_tonelli_eventually ho hu hU he hl hv hk hs hp hm
    hζ hc hz hS hr] with i hi
  exact (hi E).symm

end Crossing.Contact
end
