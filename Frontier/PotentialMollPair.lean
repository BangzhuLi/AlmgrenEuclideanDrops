import Frontier.PotentialMollVarying
import Frontier.OriginalMaps

/-! At the actual inverse jet the smooth gradients, Hessians,
inverse costs and weighted traces converge on the same conull set. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian Crossing.Cycles
variable {n : ℕ} {k φ : Model.X n → ℝ} {K E : Set (Model.X n)}
  {p : Model.X n → Model.X n} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {Φ : ℕ → Model.X n → ℝ} {L : ℕ → ℝ≥0} {s : ℕ → ℝ}

theorem ZeroScalePair.potentialMoll_test_limits (h : ZeroScalePair K E p φ H U)
    (he : ∀ x ∈ interior (convexHull ℝ (volume.restrict E).support),
      ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn (dualValue φ) (Φ i) W)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    let q := fun i => gradient (potentialMoll volume k (Φ i) (s i))
    ∀ᵐ y ∂volume.restrict E,
      Tendsto (fun i => q i y) atTop (𝓝 (gradient (dualValue φ) y)) ∧
      Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (U y)) ∧
      Tendsto (fun i => inverseCost (q i y) (fderiv ℝ (q i) y)) atTop
        (𝓝 (inverseCost (gradient (dualValue φ) y) (U y))) ∧
      ∀ c : ℝ, Tendsto
        (fun i => c * LinearMap.trace ℝ (Model.X n) (fderiv ℝ (q i) y).toLinearMap)
        atTop (𝓝 (c * LinearMap.trace ℝ (Model.X n) (U y).toLinearMap)) := by
  intro q
  let T : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (Model.X n)).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  filter_upwards [h.support_hull.1,h.inverse_hessian] with y hy hd
  obtain ⟨h₁,h₂⟩ := potentialMoll_varying_limit (he y hy) hd hl hc hk hs hp hm hr
  refine ⟨h₁,h₂,((inverseCost_continuous _).tendsto _).comp (h₁.prodMk_nhds h₂),?_⟩
  intro c
  exact ((T.continuous.tendsto (U y)).comp h₂).const_mul c

end Crossing.Contact
end
