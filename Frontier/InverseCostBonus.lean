import Frontier.SmoothTraceResidual
import Frontier.ResidualFatou
import Frontier.TraceRetention
import Frontier.InverseMargin

/-! The scalar residual argument retains the full inverse cost and the
singular bonus.  The convergence of the smooth jets and the local bound
are explicit analytic inputs of this intermediate lemma. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {k ζ ψ : Model.X n → ℝ} {m : Measure (Model.X n)}
  {V U : Set (Model.X n)}

theorem TraceMeasureOn.inverseCost_liminf [SFinite m]
    (h : TraceMeasureOn V ψ m) (ho : IsOpen U) (hu : U ⊆ V) (hU : m U < ⊤)
    {Φ : ℕ → Model.X n → ℝ} {B : ℕ → ℝ≥0} {s : ℕ → ℝ}
    (he : ∀ᶠ i in atTop, EqOn ψ (Φ i) U)
    (hl : ∀ i, LipschitzWith (B i) (Φ i)) (hv : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hev : ∀ z, k (-z) = k z) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hz : ∀ z, ζ z ∈ Icc (0:ℝ) 1)
    (hS : tsupport ζ ⊆ U) (hr : Tendsto s atTop (𝓝[>] 0))
    {S E : Set (Model.X n)} {a : Model.X n → ℝ}
    (hn : 1 ≤ n) (hE : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hΩ : ∀ᵐ x ∂volume.restrict E, x ∈ V) (ha : Measurable a)
    (hdec : m = m.singularPart volume + (volume.restrict V).withDensity
      (fun x => ENNReal.ofReal (a x))) (hs' : ∀ x ∈ S, ζ x = 1)
    (hspos : ∀ i, 0 < s i)
    {p : Model.X n → Model.X n} {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    {M : ℝ}
    (hla : ∀ᶠ i in atTop, ∀ y ∈ tsupport ζ,
      ‖gradient (potentialMoll volume k (Φ i) (s i)) y‖ ≤ M)
    (hj : ∀ᵐ y ∂volume.restrict E,
      Tendsto (fun i => gradient (potentialMoll volume k (Φ i) (s i)) y) atTop (𝓝 (p y)) ∧
      Tendsto (fun i => fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) y)
        atTop (𝓝 (H y)) ∧ a y = LinearMap.trace ℝ (Model.X n) (H y).toLinearMap) :
    (∫⁻ y in E, ENNReal.ofReal (inverseCost (p y) (H y))) +
      ENNReal.ofReal ((W M ^ 3)⁻¹) *
        (m.singularPart volume (S ∩ volumeDensityOne E) +
        (1/2 : ℝ≥0∞) * m.singularPart volume (S ∩ reducedBoundary E)) ≤
    liminf (fun i => ∫⁻ y in E, ENNReal.ofReal
      (inverseCost (gradient (potentialMoll volume k (Φ i) (s i)) y)
        (fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) y))) atTop := by
  let u i := potentialMoll volume k (Φ i) (s i)
  let q i := gradient (u i)
  let F i y := inverseCost (q i y) (fderiv ℝ (q i) y)
  let B' i y := ζ y * traceDiv (q i) y
  let T : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ (Model.X n)).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hsm i := smooth_potential_moll (hl i) (hv i) hk hs hp hm (hspos i)
  have hq (i) : ContDiff ℝ 1 (q i) := smooth_gradient_C1 (hsm i).1
  have hT := h.potentialMoll_liminf ho hu hU he hl hv hk hev hs hp hm
    hζ hc (fun z => (hz z).1) hS hr hn hE hvol hΩ ha hdec hs'
  refine residual_liminf (μ := volume.restrict E) (F := F) (B := B')
    (f := fun y => inverseCost (p y) (H y)) (b := fun y => ζ y * a y)
    (c := (W M ^ 3)⁻¹) (inv_nonneg.mpr (pow_pos (W_pos M) 3).le)
    ?_ ?_ (hζ.measurable.mul ha) ?_ ?_ ?_ hT
  · intro i
    exact ((inverseCost_continuous (Model.X n)).comp
      ((hq i).continuous.prodMk ((hq i).continuous_fderiv one_ne_zero))).measurable
  · intro i
    exact (hζ.mul (traceDiv_continuous_C1 (hq i))).measurable
  · filter_upwards [hj] with y hy
    exact ((inverseCost_continuous (Model.X n)).tendsto (p y,H y)).comp
      (hy.1.prodMk_nhds hy.2.1)
  · filter_upwards [hj] with y hy
    rw [hy.2.2]
    exact ((T.continuous.tendsto (H y)).comp hy.2.1).const_mul (ζ y)
  · filter_upwards [hla] with i hi
    exact Eventually.of_forall (smooth_trace_residual (hsm i).1 (hsm i).2.1 hz hi)

end Crossing.Contact
end
