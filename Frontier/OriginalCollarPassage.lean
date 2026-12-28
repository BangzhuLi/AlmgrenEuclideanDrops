import Frontier.OriginalCollarFlux
import Frontier.StationaryPair

/-! Passing from smooth auxiliary tests to the exact inverse. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {S : Model.X n → Model.X n} {V : ℕ → Model.X n → Model.X n} {M : ℝ}

def originalCollarDensity (g : Model.X n → ℝ) (S : Model.X n → Model.X n)
    (ψ : Model.X n → ℝ) (U : Model.X n → Model.X n →L[ℝ] Model.X n) (y : Model.X n) :=
  collarDensity g y (gradient ψ y) (S (gradient ψ y))
    (fderiv ℝ S (gradient ψ y)) (U y)

theorem ZeroScalePair.collar_passage (h : ZeroScalePair K E p φ H U)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (ha : (volume.restrict K).map p ≪ volume)
    (hg : ContDiff ℝ 1 g) (h₀ : ∀ y, ‖g y‖ ≤ 1) (h₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ 2)
    (hs : ∀ j, ContDiff ℝ 1 (V j)) (hL : ∀ j, LipschitzWith L (V j))
    (hm : 0 ≤ M) (hM : ∀ j z, ‖V j z‖ ≤ M * W z)
    (hj : ∀ᵐ z ∂volume, Tendsto (fun j => V j z) atTop (𝓝 (S z)) ∧
      Tendsto (fun j => fderiv ℝ (V j) z) atTop (𝓝 (fderiv ℝ S z))) :
    let f := originalCollarDensity g S (dualValue φ) U
    IntegrableOn f E ∧ |∫ y in E, f y| ≤ collarTestScale L M * inverseLoss E (dualValue φ) U := by
  intro f
  have hT j := originalCollarFlux_test hg (hs j) h₀ h₁ (hL j) hm (hM j)
  have hh := h.forward_hessian.filter_mono ha.ae_le
  rw [← h.backward] at hh
  have hd := ae_of_ae_map (gradient_measurable _).aemeasurable hh
  have hp := (hd.and h.right).mono fun _ hy => And.intro hy.1.1 hy.2
  have hlim := hj.filter_mono ha.ae_le
  rw [← h.backward] at hlim
  have hx : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (originalCollarFlux g (V j)) (gradient (dualValue φ) y) y (U y))
      atTop (𝓝 (f y)) := by
    filter_upwards [ae_of_ae_map (gradient_measurable _).aemeasurable hlim] with y hy
    refine Tendsto.congr' (Eventually.of_forall fun j =>
      (originalCollarFlux_trace hg (hs j) _ _ _).symm) ?_
    exact collarDensity_tendsto hg tendsto_const_nhds hy.1 hy.2 tendsto_const_nhds
  exact flux_family_absolute hn he hv (fun j => (hT j).1) (fun j => (hT j).2)
    h.convex hp h.inverse_hessian hx

end Crossing.Contact
end
